# Intent and delivery boundaries

## Compile structural and behavioral models

`intent~compiler-foundation~1`

Build a structural Clafer-to-Alloy compiler in Lean 4 in this separate repository,
using Clafer Semantics as its independent mathematical foundation and the Haskell
Clafer compiler as a compatibility reference. Publish the source under MIT, with
public issues and pull requests, IntentBond traceability and manual task intake.
Avoid unnecessary infrastructure by checking reusable implementations before
writing new ones and recording concrete reasons for custom solutions.
Provide a separately reviewed behavioral profile while preserving the structural
compiler and its evidence. Keep the complete behavioral source workflow distinct
from the narrower resolved-IR first slice.
Keep compiler feedback independent of unchanged reference-tool qualification,
while retaining complete qualification before acceptance.

Needs: req

The selected [rich/core extension](rich-core.md) preserves resolved modeling
intent and adds [parent-lifetime past operators](past.md) under a separate profile.
Its compiler integration requires independent review. Finality core erasure keeps
both shallow head/reference stability and complete target-image stability while
preserving independently replayable constraints. Modelers can select initializer
timing independently of declaration multiplicity in the
[initializer clock profile](behavioral-frontend.md#explicit-initializer-clocks).

## Current boundary

The compiler accepts the selected structural and behavioral source languages
through separate commands. Guarded M1 resolved IR produces checked static Alloy;
the behavioral source workflow produces temporal Alloy. Both require explicit
bounds. The
[source pipeline](pipeline.md) composes parsing, declaration resolution/defaulting,
typed constraint elaboration, inherited realization and expression encoding.
Its assurance includes M1 soundness and finite bounded completeness, expression
preservation, and full integer source-model composition under the stated
representation, scope and observation assumptions. Grammar-to-parser correspondence
and native/serialized execution remain tested boundaries. Source defaults follow
the adopted upstream [child-default policy](resolution.md#declarative-lookup-and-defaults):
numeric groups other than `0..*` make unannotated children optional. This practical
language evolution from SoSyM Appendix 3 preserves the paper-era convention in
the upstream historical checkpoint.

The [qualification inventory](qualification.md#feature-and-evidence-inventory)
links each supported feature to its contract and evidence. Each generated
qualification candidate needs independent semantic review. The [roadmap](https://github.com/kbak/clafer-compiler-lean/issues/4)
and linked issues retain delivery and acceptance history.

New compiler features require explicit selection and accepted dependencies.
Approval of a roadmap does not start its implementation tickets. The selected
[behavioral contract](behavioral.md) defines the explicit temporal profile,
retaining the structural compiler as its regression baseline. The
[final integration gate](qualification.md#main-integration) requires an accepted
immutable upstream-main pin, full qualification and concrete merge authorization.

Declaration initializers are hard equations on traces. The
[accepted initializer contract](behavioral-frontend.md#hard-declaration-initializers)
preserves authored clocks, original RHS environments and inherited obligations,
including inactive empty heads. Static source selection remains independent of
generated lifetime anchors.

Dependencies flow one way: `ClaferCompiler -> Clafer -> FormalCD -> DPGraph -> Mathlib`.
Upstream owns mathematical meanings, accepted source corrections and reusable
results. This repository owns executable representations, the frontend, Alloy
backend and compiler-specific proofs. The Lake dependency pins the upstream
commit; no semantic definitions are vendored here. The [build contract](build.md)
records executable/proof boundaries. Existing MIT licensing is retained.

The [three-way comparison](comparison.md) connects actual native-generated
Alloy and strict instance decoding to the pinned checker and Haskell comparison.
Its finite execution evidence complements the independent M1 preservation proofs.
The structural and behavioral comparisons use the merged Haskell 0.5.8 release
through the accepted upstream adapter and explicitly selected behavioral profile.
These external reference profiles do not expand the selected compiler language.
The historical [temporal comparison tools](oracles.md#temporal-provisioning-execution-and-replay)
reproduce the pinned 0.5.7 candidate's bounded Alloy queries and retained traces;
they do not implement behavioral compilation or prove source preservation.
The separate [PR113 delta candidate](oracles.md#pr113-delta-qualification-candidate)
qualifies later Haskell naming, modifiers, patterns and explicit output through
fresh bounded comparisons while preserving both historical profiles.
The separate [temporal target](alloy-temporal.md) supplies independent target
meaning and checked serialization for the behavioral encoder.
The [first-slice encoding](behavioral-encoding.md) connects admitted behavioral
IR to that target with a global trace representation, signed formula transport
and structural snapshot proofs. Its native/Analyzer evidence remains separate
from kernel proofs and full-profile qualification.
The [full encoding](behavioral-encoding.md#full-profile-runtime) accepts elaborated
model/check/run requests with the complete partial-expression surface and rich
structural core. Its concrete trace representation retains all ordinary identities
and completes finite integer observations into the mathematical integer carrier.
[Absent reference observations](behavioral-encoding.md#absent-reference-observations)
are empty, while checked decoding retains total scalar storage and each identity's
history. Parent cancellation and empty partial observations keep their adopted
source meanings.
The component contract records the recursive preservation, scope premises and
composed in-memory proof boundary. The [source CLI](behavioral-source.md) composes these APIs with explicit full-profile
bounds and property commands. Final qualification and independent acceptance
remain separate gates.
The [resolved behavioral runtime](temporal-runtime.md) adds strict JSON input,
solver-free native compilation, actual Analyzer trace decoding and exact
three-way candidate comparison. Replay preserves complete frames and the loop;
its paired-source and first-slice limits remain explicit.
The [generated-trace walkthrough](temporal-comparison.md#generated-trace-walkthrough)
illustrates verified checking with an actual Analyzer witness, missing events and
an obligation whose witness lies across the loop edge.

The [full source workflow](behavioral-source.md) adds runtime-only compilation,
strict scalar trace decoding and retained exact-observation comparisons. Its
executable finite source observer is a tested boundary, distinct from the existing
kernel-checked first-slice checker and full preservation theorems.

The behavioral [literal-empty source policy and warnings](behavioral-frontend.md#literal-empty-navigation-and-successful-warnings)
make literal-rooted navigation explicit and provide nonfatal source reports.
The static profile, arithmetic admission and strict partiality remain authoritative
at their existing boundaries.

## Delivery and selected language scope

The [roadmap](https://github.com/kbak/clafer-compiler-lean/issues/4) delivers:

- **M0:** reviewed contracts, then a reproducible build and comparison tools.
- **M1:** the exact upstream guarded effective structural core, compiled through
  a resolved-IR API and native IR-to-Alloy CLI with explicit bounds.
- **M2:** the upstream typed static core, selected inherited realization and text
  frontend: Boolean logic, sets/relations, navigation, finite quantifiers,
  cardinality, the `noclafer` empty collection literal, singleton integer extraction
  and integer addition/subtraction.
  Enums, strings/reals, multiplication/division/aggregations and other wider
  Haskell features are explicitly deferred.
- **M3:** integrated source-text CLI, complete supported Appendix 6 telematics
  model, composed assurance and candidate qualification.

The [architecture contract](architecture.md) specifies the detailed feature matrix,
interfaces, arithmetic policy, ownership and required theorem shapes. Source and
target meanings must be independent. Tested bounded agreement is distinct from
proved soundness/completeness within stated representation and scope bounds;
neither establishes unrestricted Haskell compatibility or unbounded UNSAT.

The [source register](sources.md) pins both guides and records their different
roles. A SoSyM research tag or maintenance branch is not a compiler prerequisite.

## Review boundaries

The adopted upstream-core M2 scope fixes the selected surface forms, diagnostics,
conservative arithmetic admission and finite observation bridge. Exact delivered
APIs and proof assumptions live in the component contracts below. Scope changes
and semantic acceptance require explicit review; see the
[review handoff](architecture.md#review-handoff).

## Documentation map

- [Requirements](spec.md): compiler, assurance and workflow obligations.
- [Architecture](architecture.md): feature, interface, assurance and ownership contract.
- [Behavioral source workflow](behavioral-source.md): native model/check/scenario commands, exact scalar observations and qualification boundaries.
- [Behavioral source frontend](behavioral-frontend.md): authored grammar, source requests, checked elaboration and range obligations.
- [Behavioral structural handoff](behavioral-structure.md): resolved admission, defaults, navigation, finite integers and downstream proof obligations.
- [Aggregate abstract multiplicity](abstract-multiplicity.md): the explicit profile, global/per-parent counts, common-core lowering and assurance boundaries.
- [Behavioral integration](behavioral.md): complete profile, trace assurance, task ownership and final integration gates.
- [Sources](sources.md): immutable baselines, paper locators and upgrade policy.
- [Native CLI](cli.md): source/IR commands, strict JSON, diagnostics and runtime boundary.
- [Source pipeline](pipeline.md): integrated compilation, full-model proofs and complete telematics.
- [Qualification](qualification.md): feature inventory, benchmarks and candidate review.
- [Key proved properties and reuse](lessons.md#key-proved-properties): readable guarantees, assumptions, exact theorem links and proof/execution boundaries; reuse and Haskell comparison findings.
- [Build](build.md): module ownership, dependency preparation and kernel/native checks.
- [Three-way comparison](comparison.md): exact candidates, decode, search and replay.
- [Instance-check walkthrough](instance-checks.md): the roles of Haskell, Alloy and Lean; why display, version and complete telematics examples pass or fail.
- [Instance-check reference](instance-checks-reference.md): runner setup, fixture mappings, replay and backend integration.
- [Choco instance checks](choco.md): checking another generator and detecting lost objects or links.
- [Choco adapter](choco-adapter.md): explicit-model provisioning, extraction, supported profiles and replay.
- [Z3 temporal trace checks](z3-traces.md): checking bounded, `k`-induction and `l2s` Z3 temporal traces with arbitrary-precision Lean observation and exact Alloy 6.
- [Oracles](oracles.md): external tools, fixture admission, replay and triage.
- [IR](ir.md): executable declarations, resolved structural normalization and exact upstream admission proofs.
- [Behavioral IR](behavioral-ir.md): first-slice admission, trace observations and signed interpretation.
- [Behavioral encoding](behavioral-encoding.md): temporal lowering, global identities, snapshot correspondence and bounded evidence.
- [Trace-check walkthrough](temporal-comparison.md): why temporal checking needs histories, identities and the repeating loop.
- [Temporal runtime](temporal-runtime.md): resolved CLI, strict schemas, exact lassos, verified evaluation, replay and runtime boundaries.
- [Expressions](expressions.md): typed static syntax, full-integer observation and proof boundaries.
- [Expression encoding](expression-encoding.md): source constraint encoding, observation bounds and conditional preservation proofs.
- [Alloy core](alloy-core.md): independent target API, bounds, correspondence and tests.
- [Alloy temporal target](alloy-temporal.md): independent trace meaning, bounds, history and checked temporal serialization.
- [Alloy text](alloy-text.md): naming, source maps, checked serialization and its proof boundary.
- [Structural encoding](structural-encoding.md): M1 target layout, generation and local proofs.
- [Inherited realization](inherited-realization.md): original objects/links, context views and structural preservation.
- [Structural correctness](structural-correctness.md): finite representation, M1 soundness, bounded completeness and review boundary.
- [Source constraints](constraints.md): inference rules, automatic elaboration, attachment and meaning proofs.
- [Resolution](resolution.md): source identities, lookup, defaults, admission and proof boundaries.
- [Super lookup contract](super-lookup.md): static/behavioral distinctions, inherited/qualified rules and source-correspondence boundaries.
- [Parser](parser.md): authored static grammar, source diagnostics, reuse and assurance limits.
- [Contribution guide](../CONTRIBUTING.md): workflow and validation.
- [Agent guidance](../AGENTS.md): the same workflow for coding agents.
- [Security policy](../SECURITY.md): supported versions and private reporting.
