# Validate Z3 temporal traces

The [Choco instance adapter](choco.md) checks static configurations returned by the
Java Choco generator. The `clafersg` solution generator also includes a temporal
Z3 backend (`--backend z3`) supporting bounded trace enumeration (`--tl`),
bounded assertion verification (`-v`), unbounded `k`-induction safety
verification (`--z3-k-induction`), and finite-state generalized Büchi `l2s`
liveness verification. This adapter checks actual traces returned by Z3 against
Lean's elaborated behavioral model and, whenever a trace fits within explicit
finite bounds, against pinned Alloy 6.

## How a Z3 trace reaches the checkers

Both Lean and Z3 consume the same directive-free `.cfr` source text. Z3 enters
temporal mode via `Z3Options.traceLength` rather than authored source directives,
preserving Lean's rejection of `//# OPTIONS` headers.

```mermaid
flowchart TD
  source["Original source and bounds"] --> inspect["Lean behavioral elaboration<br/>(tests/Z3InspectNative.lean)"]
  source --> z3["Z3Traces.java<br/>(generate | check | kinduction)"]
  inspect -->|Scope map by declaration path| z3
  z3 -->|clafer-z3-traces/1 XML| validate["Validate complete declaration bijection,<br/>scopes, reference modes and modifiers"]
  inspect -.->|Authoritative declarations| validate
  validate -->|Returned traces and witnesses| decode["Decode clafer-behavioral-trace/2<br/>(fixed types, parents, refined refs, live ints)"]
  decode --> obs["Arbitrary-precision Lean Observation<br/>(model and assertion verdicts)"]
  supplied["Separately supplied / mutated trace"] --> obs
  obs -->|Within explicit finite bounds| alloy["Exact pinned Alloy 6 check<br/>(behavioral_source.Runtime)"]
  obs -->|Exceeds Alloy bitwidth, interval or range rules| outside["outside_alloy_bounds<br/>(Observation verdict retained)"]
  alloy --> bundle["Sealed external evidence bundle and replay"]
  outside --> bundle
```

1. **Independent elaboration:** `tests/Z3InspectNative.lean` runs Lean's
   `Frontend.Behavioral.parseAndElaborate` and `Driver.BehavioralSource.inspectRequest`
   without Alloy bitwidth lowering or `RangeRules` restrictions. It uses only
   compiler runtime modules (checked via `lake query +tests.Z3InspectNative:transImports`
   to have zero `Clafer.*`, `Mathlib.*`, `SemanticsBridge` or `Correctness`
   imports) and preserves arbitrary-precision integer constants and expressions.
2. **Complete declaration validation:** `Z3Traces.java` exports every parsed
   declaration (`uid`, `ident`, `parent`, `super`, `abstract`, `enum`,
   cardinality, group cardinality, reference mode/target, modifiers, and applied
   `Z3Backend.scopes()`) in closed XML schema `clafer-z3-traces/1`. Before any
   trace is decoded, `scripts/comparison/z3_traces.py` checks an exact bijection
   by structural path against Lean's elaborated declarations, including effective
   inherited modifiers and explicit per-declaration scopes.
   On temporal `enum` declarations, Java's `ToCore.lowerEnums` attaches `final`
   to both the abstract enum family and its literals, whereas Lean attaches
   `final` to each literal only; the envelope check records that known difference
   on the abstract enum family while still requiring exact modifier agreement on
   every concrete declaration (catching any non-literal subtype that would inherit
   different finality).
3. **Strict identity decoding:** Z3's `Sugarer` runs with `useUids=true` and
   `addTypes=false`, giving every live object a globally unique `uid$ordinal`
   identity across all trace frames. The decoder rejects unknown or duplicate
   objects, abstract direct objects, type or parent drift across states, dangling
   parents or reference targets, invalid lasso loops, and missing scalar values
   on live integer references. Refined and inherited object references populate
   reference rows for every object-reference ancestor declaration, matching Lean's
   representation contract.
4. **Two-tier semantic checking:**
   - **Arbitrary-precision `Observation`:** runs unconditionally on every decoded
     trace and supplied control, separating `model` (`satisfied`/`violated`/
     `undefined`) from `assertion` (`holds`/`false`/`undefined`). This verifies
     witnesses with integers exceeding 16-bit Alloy bounds (such as `x = 200`
     under a 4-bit Alloy bound) as well as strict zero-divisor `UNDEFINED`
     assertions.
   - **Exact pinned Alloy 6:** runs via `behavioral_source.Runtime.compare`
     whenever the trace fits within the explicit `clafer-behavioral-bounds/2`
     step, object, declaration-scope, bitwidth and integer-interval bounds and
     Lean's Alloy backend admits the query expressions. When a trace exceeds those
     finite bounds or triggers Alloy's conservative `behavioral.integer-range` or
     `behavioral.possible-zero-divisor` diagnostics, the adapter records
     `alloy: "outside_alloy_bounds"` alongside the exact diagnostic or bound
     reason while retaining the completed `Observation` verdict.

## Modes and verified outcomes

| Mode | Z3 API | Checked verdicts and witnesses |
| --- | --- | --- |
| `generate` | `Z3Backend.nextTrace()` | Every returned lasso trace is checked against the model by `Observation` and Alloy 6 (`exhausted` or `limit` termination recorded; rejected traces are retained, never filtered). |
| `check` | `Z3Backend.checkAssertions()` | `HOLDS` (no witness), `COUNTEREXAMPLE` (`model=satisfied`, `assertion=false`, verified by both `Observation` and Alloy 6), and `UNDEFINED` (`model=satisfied`, `assertion=undefined`, e.g., division by zero verified by arbitrary-precision `Observation` with Alloy reporting `outside_alloy_bounds` / `behavioral.possible-zero-divisor`). |
| `kinduction` | `Z3Backend.checkAssertionsByKInduction(maxK, maxSuffix)` | `PROVED` (unbounded safety or finite-state `l2s` liveness), `VACUOUS` (e.g., `NoInitPath` under trace-wide T1 scope exhaustion), `UNCONFIRMED_COUNTEREXAMPLE` (strictly increasing non-lasso counter without a false lasso), `INCONCLUSIVE`, and certified `COUNTEREXAMPLE` / `UNDEFINED` lasso witnesses verified by `Observation` (and Alloy 6 when in bounds). |

## Negative controls and strict boundaries

The [regression suite](../tests/test_z3_traces.py) verifies not only passing Z3
traces, but also that errors are caught:

- **Modifier and liveness mutations:** swapping a `finalref` target across live
  states, or keeping an eventually-absent head alive in every frame, is rejected
  by both `Observation` (`violated`) and Alloy 6 (`bounded_unsat`).
- **Assertion counterexample control:** supplying a valid model trace where an
  assertion holds (`G (x >= 0)`) against a `check` query is rejected
  (`model=satisfied`, `assertion=holds`, `alloy=bounded_unsat`).
- **Damaged Z3 export:** removing a required reference from a returned trace XML
  is decoded and retained as a model violation (`violates=1`, `complete=True`),
  never silently dropped.
- **Malformed XML and operational failures:** XML declarations (`<!DOCTYPE`),
  truncated XML, declaration/scope/modifier mismatches, invalid loops, type or
  parent drift across states, and subprocess failures (`error`, `unsupported` on
  `UnsupportedModel` exit 3, `timeout`) all fail closed in sealed evidence bundles.

## Reuse and trust boundary

This adapter reuses the pinned [Choco tools build](choco-adapter.md#setup)
(`scripts/comparison/choco_build.py`, which compiles `Z3Traces.java` alongside
`ChocoInstances.java` against `chocosolver.jar`), JDK 21's built-in
`XMLStreamWriter`, Python's `xml.etree.ElementTree`, `behavioral_observation.Observation`,
and `behavioral_source.Runtime`. No new third-party runtime dependency or license
is introduced.

External parsing, XML extraction, native `Z3InspectNative` execution, `Observation`
evaluation, Z3 solving and Alloy solving are **tested external boundaries**, not
kernel-proved theorems. Checking returned traces validates concrete witnesses
produced by Z3; it does **not** prove Z3's `PROVED`, `HOLDS`, `VACUOUS` or
`exhausted` claims, nor does it establish that Z3 enumerates every valid trace.

## Setup, run and replay

Provision the [oracle tools](oracles.md) and the [Choco/Z3 tools](choco-adapter.md#setup)
(which builds `classes/Z3Traces.class` alongside `classes/ChocoInstances.class`),
then run the built-in demonstration in a fresh external directory:

```sh
lake build
z3_demo=$(mktemp -d)
python3 scripts/comparison/z3_traces.py demo \
  --choco-tools "$CLAFER_CHOCO_TOOLS" \
  --oracle-tools "$CLAFER_ORACLE_TOOLS" \
  "$z3_demo/run"
```

The demonstration exercises bounded `finalref` generation, unbounded `k`-induction
safety proof plus certified counterexample on an integer counter, and a
finite-state `l2s` liveness counterexample. Replay any sealed case directory
(re-running Z3, checking the manifest against tampering, and replaying every
retained exact Alloy comparison):

```sh
python3 scripts/comparison/z3_traces.py replay \
  --choco-tools "$CLAFER_CHOCO_TOOLS" \
  --oracle-tools "$CLAFER_ORACLE_TOOLS" \
  "$z3_demo/run/kinduction" "$z3_demo/kinduction-replay"
```

To check another directive-free behavioral model and explicit bounds file:

```sh
python3 scripts/comparison/z3_traces.py check \
  --choco-tools "$CLAFER_CHOCO_TOOLS" \
  --oracle-tools "$CLAFER_ORACLE_TOOLS" \
  --bounds /path/to/bounds.json --mode kinduction --tl 4 --max-k 10 \
  /path/to/model.cfr "$z3_demo/custom"
```
