# Behavioral source frontend

The explicit `behavioral-0.5.8/v2` parser accepts authored behavioral
syntax and retains the original source. It is separate from the static parser
and from first-slice `behavioral-core/1` admission. The
[completion matrix](behavioral.md#complete-feature-and-evidence-matrix) retains
all C7 obligations. `parseAndElaborate` now constructs source model/check/run
requests for the accepted expression surface. Successful expression elaboration
carries a derivation from independent source rules; the interpretation bridge
composes it with signed normalization. Whole-expression range checking retains
all intermediate obligations under explicit structural observation budgets.
Grammar recognition remains tested, and independent semantic acceptance remains
required. Parsing success is not successful compilation or semantic admission.

## Authored syntax and grammar

[`Frontend.Behavioral.parseBehavioral`](../ClaferCompiler/Frontend/Behavioral/Parser.lean)
takes an explicit profile, logical filename and source string. It returns
[`Behavioral.Document`](../ClaferCompiler/Frontend/Behavioral/Surface.lean) or the
existing diagnostic schema. The document preserves the full input bytes, every
expression/element span, aliases, declaration headers, repeated modifier tokens,
guards, binder names and assertion-versus-constraint kind. Spans remain zero-based
half-open UTF-8 byte offsets into the original source, including CRLF and Latin-1
identifiers. The structural resolver is not run by this API.

The independent grammar below specifies the accepted source categories. `E27`
contains names, `noclafer`, natural literals and parenthesized `E0`; tighter categories
coerce to looser ones. Ordinary infix rows associate left. Transitions associate
right. The operand categories matter: a lower-precedence prefix needs parentheses
in a tighter context.

| Category | Productions / operand categories |
| --- | --- |
| `E0` | `E1 arrow E0`, or `E1` |
| `E1` | `quant [disj] names : E21` followed by a bar and `E1`; `if E1 then E1 else E1`; `let name = E16 in E1`; or `E2` |
| `E2` | `never`, `sometime`, `lonce`, `always` followed by `E3 scope`; `E3 must precede E3 scope`; `E3 must follow E3 scope`; `initially E3`; `finally E3`; or `E3` |
| `E3`–`E7` | `<=>`, `=>`, `\|\|`, `xor`, `&&`, respectively |
| `E8`–`E9` | `U`/`until`, `W`/`weakuntil`, respectively |
| `E10` | `X`/`next`, `F`/`eventually`, `G`/`globally` followed by `E10` |
| `E11` | `! E11` |
| `E15` | comparisons `=`, `!=`, `<`, `>`, `<=`, `>=`, `in`, `not in` |
| `E16` | `some`, `no`/`not`, `one`, `lone` followed by `E20`; `sum name : E21 where E1 \| E16`; `product name : E21 where E1 \| E16` |
| `E17`–`E18` | `+`, `-`; then `*`, `/`, `%` |
| `E19` | `min E20`, `max E20` |
| `E20` | `sum E21`, `product E21`, `# E21`, `- E21` |
| `E21`–`E26` | `<:`, `:>`, `++`/comma, `--`, `**`, then `.`/`&` |

Because a filtered comprehension body parses at `E16`, lower-precedence `E1`
expressions such as `if ... then ... else ...` require parentheses in body
position (for example `sum v : A where some v | (if v.x > 0 then v.x else 0)`);
omitting parentheses reports `parser.precedence`.

`quant` is `all`, `some`, `no`/`not`, `one` or `lone`. `names` is a nonempty
semicolon-separated name list. `arrow` is `-->`, `-->>`, `-[ E1 ]->` or
`-[ E1 ]->>`. `scope` is empty, `before E11`, `after E11`,
`between E11 and E11` or `after E11 until E11`. All six pattern rows in all five
scopes are retained as authored syntax; parsing does not replace their meanings
with the pinned Haskell expansions.

A declaration contains optional `abstract`, a list of `initial`, `final`,
`finalref` and `finaltarget` tokens, optional group, name, optional super/reference,
optional cardinality, optional `= E0` or `:= E0`, optional `arrow E0`, and children.
Both reference-modifier orders and repeated tokens are legal. The selected
super position accepts a name or dot-separated path; reference type positions
remain single names. `SuperPath` retains every token and the whole path span,
and declaration projection preserves it for the independent lookup relation. The use shorthand retains its
existing name/cardinality/children shape. Enums are top-level nonempty
`enum name = literal | literal ...` declarations. Properties are bracketed lists
of `E0`, optionally preceded by `assert`, at top level or within a declaration.
There is no new `scenario` keyword. `Elaborated.run` accepts additional bracketed
constraints with caller-selected attachment IDs from the elaborated model;
`Elaborated.check` selects an authored assertion by index, `Elaborated.checkAll`
selects every authored assertion in assertion index order
(`0 .. assertions.length - 1`, matching `model.assertions` / owner declaration
order), and `Elaborated.checkBatch` selects a caller-chosen list of assertion
indices.

Indentation and explicit braces follow the existing
[layout contract](parser.md). Tabs in leading indentation and inconsistent
indentation are malformed. Runtime strings/reals/doubles/Booleans, objectives,
backend escapes, directives and qualified module names remain unsupported.
Profile rejection precedes lexing. Source negation stays in the tree; the parser
does not change assertion failure into source negation or move nested properties.

## Declaration and modifier binding

[`bindDeclarations`](../ClaferCompiler/Frontend/Behavioral/Declarations.lean)
expands enums using the C6 declaration constructors, retains a behavioral tree,
and projects declarations into the accepted structural resolver. Successful
results carry inductive `ExpandsList` and `ProjectsList` derivations as well as
the resolver's independent source/table correspondence and structural admission.
Enum literals acquire explicit `final` markers. The retained headers preserve
initializers, declaration transitions and every authored modifier token.

Properties keep their kind, owner, element/body positions, expressions and spans.
Inherited properties occur once at their authored attachment. The projection uses
empty structural constraint markers to request the integer universe. A final
top-level marker reserves that domain even when the original model has no
expressions, so separately supplied scenarios use the same built-in integer
type as inline constraints. `BoundDeclarations.integerDomain` proves its
presence from the resolver correspondence. Markers are appended after existing
elements, so they cannot shift authored paths. These markers are not behavioral
constraints; expression interpretation always uses the retained behavioral tree.

[`bindModifiers`](../ClaferCompiler/Frontend/Behavioral/Modifiers.lean) checks the
exact ordered token-to-modifier correspondence, including repetitions.
[`effective` and `expansions`](../ClaferCompiler/IR/Behavioral/Modifiers.lean)
accumulate every modifier along validated ancestor lists and emit every required
placement/formula. The [modifier bridge](../ClaferCompiler/SemanticsBridge/Behavioral/Modifiers.lean)
proves correspondence with upstream `Modifiers.Effective` and, under
`Structural.Valid`, equivalence with model-wide `Modifiers.Holds`. Neither
reference-modifier order collapses to `final`. These results establish modifier
meaning independently of property expression synthesis.

## Hard declaration initializers

[`headerProperties`](../ClaferCompiler/Frontend/Behavioral/Headers.lean) retains
both `=` and `:=`, declaration identity, source span and the original enclosing
attachment. Outgoing transitions remain attached to the declaration itself.
`HeaderElaborates` and `elaborateHeader_sound` connect successful synthesis to
retained authored headers, checked structural provenance, independently resolved
RHS expressions and typed equation construction.

`=` compares the complete dereferenced target image at every live enclosing
context. Empty declaration heads suppress the whole RHS observation, including
undefined temporal conditions. This declaration guard is independent of ordinary
strict implication. The historical `Primitive.constantInitializer` API retains
its explicit strict operand-definedness contract; source headers use the new rule.

[`InitializerClassification`](../ClaferCompiler/Frontend/Behavioral/InitializerClassification.lean)
uses authored abstractness, omission versus explicit multiplicity, structural
parent and effective parent group. In the shorthand, concrete at-most-one declarations use
`instanceBirth`; plural declarations use `parentBirth`. Abstract omitted
multiplicity uses `instanceBirth` regardless of the group default. Parentless
abstract explicit `*` or `0..*` uses `globalZero`; other explicit bounds are
unsupported. Abstract singles require an independently established at-most-one
RHS result. [`InitializerBounds`](../ClaferCompiler/SemanticsBridge/Behavioral/InitializerBounds.lean)
proves the conservative native rules against the actual expression evaluator and
`Structural.Valid`: declaration bounds, functional parent/reference navigation,
scalar integer/extremum results, intersection/difference, identical literal unions
and strict conditionals. It does not use constraint truth or backend scopes.
Failure to establish a bound is an unsupported-form diagnostic, not a changed clock.

[`initializerFormula`](../ClaferCompiler/Frontend/Behavioral/Elaborate.lean)
uses the existing quantifier guard and `initially` interpretation. Singles observe
each head at its own births, including rebirth; collections observe the original
parent at its births; globals observe the permanent root at zero. Generated
`inContext` atoms move the birth test to a head and restore its fixed original
parent or root for the complete RHS. `equalClosed` retains a collection with zero
outer lexical slots, so generated capture slots cannot bind authored names.
Authored nested binders and temporal conditions remain intact. This preserves the
[accepted `Box` counterexample](https://github.com/kbak/clafer-semantics/blob/a18890612e38872f3fb5842ed323042aea34e1ed/docs/behavioral-initializers.md):
the disappearance of `Box` must not turn its original RHS next condition into
child-context cancellation. `this`, `parent`, `root` and sibling lookup retain
that same original environment.

Inherited and own equations are conjoined over their original declaration views;
refinement does not replace an inherited obligation or split a global collection.
An own `:=` under inherited `=` is accepted without a blanket tautology warning.
Temporal selection scans authored syntax before enum/header expansion. An
initializer token alone does not select temporal semantics; without an authored
temporal feature, unannotated initializers use the ordinary aggregate equation.
An [explicit clock](#explicit-initializer-clocks) applies only to its own header.

[`InitializerClassification`](../ClaferCompiler/SemanticsBridge/Behavioral/InitializerClassification.lean)
connects checked provenance and native classification to upstream
`Structure.elaborate`. [`InitializerTransport`](../ClaferCompiler/SemanticsBridge/Behavioral/InitializerTransport.lean)
instantiates the accepted transport API with the actual full RHS evaluator.
[`InitializerMeaning`](../ClaferCompiler/SemanticsBridge/Behavioral/InitializerMeaning.lean)
connects generated equations to upstream production `Meaning` using actual
structural fibers and inherited-reference owners. Its assumptions include
`Structural.Valid`; they never assume initializer satisfaction or RHS transport.
The full expression lowering, range, completion and preservation proofs include
both generated atom constructors. Parser recognition, Python observation and
serialized Alloy execution remain tested boundaries.

Compatibility retains its substantive hypotheses. A single birth equation
collapses to a static aggregate on a constant-live trace with independently
proved singleton heads or scalar RHS. Collection constant-trace compatibility
also requires stable contexts, heads, targets and complete RHS observations.
`finalref` equivalence requires lifetime-stable complete RHS observations,
including definedness, plus independent singleton/scalar admission. `final` or
`finalref` alone does not make a changing RHS constant or defined later.

Reuse was checked against the existing certified frontend, generic quantifier
and anchor machinery, upstream classification/transport/structure/compatibility
APIs, standard `Vector`/`Fin` and the complete expression lowering. Generated
context changes are absent from ordinary source quantifiers, and strict
implication cannot supply the inactive declaration guard. The two small atom
constructors reuse those facilities without a new evaluator or library dependency.
Proof-only upstream definitions remain outside the native import closure.


## Let capture and comparison boundary

The RHS is an `E16` expression (parentheses permit looser categories), evaluated
in the previous environment before the new binder is introduced. It must
elaborate to an object/value collection or scalar integer; formulas are not
binder values. The body sees
the nearest binding at slot zero; a shadowing declaration cannot recapture its
own RHS. Captures preserve values across time and evaluate unused bindings
strictly. The native elaboration tests exercise compound RHSs, nested shadowing,
alpha-renaming and retained undefined arithmetic. Exact source/target observations
reuse the accepted upstream changing-target/set/rebirth and same-state controls.

Haskell 0.5.8 substitutes expressions. Time-spanning `let` and unused undefined
bindings therefore remain explicit comparison exclusions. Upstream resolved
capture laws do not prove parsing or named-syntax alpha-renaming. Authored temporal
selection also inspects the `let` RHS, so temporal syntax there selects the
[production initializer clocks](#hard-declaration-initializers) even when the
binding is unused. The resolved constant-initializer helper retains its separate
`Initializers.Legacy` interpretation.

## Executable reductions and proved boundary

[`IR.Behavioral.Surface`](../ClaferCompiler/IR/Behavioral/Surface.lean) supplies
resolved reductions. Patterns and transition chains are parameterized by atom
and domain families; modifiers retain the total-set specialization. These are library operations on resolved formulas; the source synthesizer below
uses them after resolving their operands.

| API | Behavior | Proof in [`SemanticsBridge.Behavioral.Surface`](../ClaferCompiler/SemanticsBridge/Behavioral/Surface.lean) |
| --- | --- | --- |
| `Patterns.expand` | All 30 accepted pattern/scope cells, including response-between and first-opener precedence-after | `Patterns.expand_interpret`, `expand_agrees`, `normalized_agrees` |
| `Transitions.sequence`, `expand` | First link conditional; subsequent sources/guards required; eventual persistence excludes entry guards | `Transitions.sequence_interpret`, `expand_interpret`, `expand_agrees` |
| `Transitions.declaration` | Retains `this` as source and context | `Transitions.declaration_interpret` |
| `Modifiers.expand` | Distinct initial, final, finalref and finaltarget placements/formulas; captured views and explicit self-survival | `Modifiers.expand_interpret`, `expand_agrees` |

Interpretation theorems establish exact equality with the accepted upstream
syntax transformations. Pattern/transition agreement then uses the independent
upstream interval/sequence meaning, for arbitrary signs, times, environments and
observations. Pattern normalization uses the existing executable normalizer and
its size witness. Modifier meaning agreement additionally requires the upstream
`Structural.Valid` premise; inherited reference observation comes from that
source interface. No source/target satisfaction assumption is hidden in syntax
agreement. The
[generic surface bridge](../ClaferCompiler/SemanticsBridge/Behavioral/GenericSurface.lean)
provides the same pattern and transition interpretation for partial atom/domain
families. The source rules below compose these reductions with expression resolution.
Target translation and native execution correctness remain separate boundaries.

The raw authored bodies remain available for strict definedness. The
[upstream partial-domain contract](behavioral.md#bounds-arithmetic-and-outcomes)
requires retaining the original expanded formula's `Defined` predicate alongside
normalized truth. The source header rules retain the independent inactive initializer guard; the range pass below
composes its arithmetic checks without assuming constraint truth.

## Partial primitives and grouped counting

[`FormulaF`](../ClaferCompiler/IR/Behavioral/Syntax.lean) parameterizes the original
executable normalizer by atom/domain families. The original `Formula k n` remains
its total-set specialization, and original admission still excludes partial atoms.
[`Primitive`](../ClaferCompiler/IR/Behavioral/Primitive.lean) represents the accepted
collection/integer expressions, distinct coercion/extraction, extrema and
occurrence-indexed folds. Its `Normalized` record retains the original tree and
the normalized truth with their correspondence proof. The
[generic normalization theorem](../ClaferCompiler/SemanticsBridge/Behavioral/Formula.lean)
establishes signed satisfaction as original strict definedness plus normalized
truth for arbitrary partial observations; the
[primitive bridge](../ClaferCompiler/SemanticsBridge/Behavioral/Primitive.lean)
instantiates the theorem with the pinned primitive syntax. No missing arithmetic
result becomes zero or a Boolean value.
`Primitive.constantInitializer` has exact interpretation equality with upstream
`Initializers.Legacy.constant`; `initializer_truth` reuses its strict presence-guarded equation
under explicit operand-definedness premises. This resolved theorem does not resolve
the source header's head/value views or prove their typing.

[`Grouped.Atom.count`](../ClaferCompiler/IR/Behavioral/Grouped.lean) retains a
complete `one`/`lone` body, arity, outer-domain expression and disjointness flag
behind the raw-body barrier. Its
[proof interpretation](../ClaferCompiler/SemanticsBridge/Behavioral/Grouped.lean)
reuses upstream `Quantifier.eval` on ordered `Fin arity` assignments, primitive
domain evaluation and upstream `Defined`/`raw`. Every admissible assignment must
have a defined body, including assignments where it is false. Captures extend
the environment without changing `this`; lexical index zero denotes the last
authored binder. The interpretation uses `U : Type` for identity carriers and
proof-only function atoms; those atoms never enter the native import closure.
Normalization preserves the grouped observation and original definedness.

[`Frontend.Behavioral.Binders`](../ClaferCompiler/Frontend/Behavioral/Binders.lean)
retains named lexical slots and anonymous generated slots. Successful lookup carries
the nearest-binding rule and original token. A checked group plan rejects empty,
duplicate or reserved binders, permits nested shadowing and indexes the exact
supplied outer context and binder list. Its new locals precede one hidden domain
capture and then the shifted outer captures.

[`IR.Behavioral.Binders.elaborate`](../ClaferCompiler/IR/Behavioral/Binders.lean)
captures the shared domain once with `letSet`. Repeated `all`/`some` use that
capture; `no` negates the grouped existential. Disjoint domains remove previously
chosen identities before body evaluation. `one`/`lone` use the single ordered-tuple
counting atom. The [binder bridge](../ClaferCompiler/SemanticsBridge/Behavioral/Binders.lean)
proves the exact domain exclusions, retained domain/outer captures and unchanged
attachment identity, and the counting interpretation. Native tests exercise group
lowering and shadowing. The source synthesizer extends the same lowering to
partial value expressions through `Expression.binders`.
[`ExpressionBinders.binders_interpret`](../ClaferCompiler/SemanticsBridge/Behavioral/ExpressionBinders.lean)
proves agreement for all five quantifiers, arbitrary arities and disjointness,
retaining the domain capture and the complete count body.

This grouping rule is a compiler composition of upstream primitives with the
adopted Alloy assignment rule. It is not an upstream authored-binder elaboration
theorem supplied by the upstream library. The compiler source judgment below
records the composition and its interpretation explicitly.

## Resolved properties and requests

[`Properties.Model` and `Request`](../ClaferCompiler/IR/Behavioral/Properties.lean)
keep model constraints, assertions and scenario additions distinct. A check
selects an existing assertion by a bounded index, a batch check (`checkAll`)
selects a list of bounded assertion indices, and a run supplies extra constraints.
Scenario extension retains every model constraint and the assertion inventory.
The [property interpretation](../ClaferCompiler/SemanticsBridge/Behavioral/Properties.lean)
uses upstream `Properties.Model.behavioral`, `Asserts` and `Possible`. It proves
scenario-extension correspondence and reuses the theorem that assertion failure
is classical negation of the complete interpreted property, including its strict
domain. Every constraint preserves its root or nested declaration attachment.
These resolved APIs assume an explicit atom/domain interpretation and observation.
The source adapter below supplies their syntax; target command execution remains
separate.
`Grouped.syntaxObservation` keeps formula syntax fixed while observations vary
with the candidate trace. `syntax_satisfaction` proves equivalence to the recursive
counting interpretation. Its generic pullback proof preserves raw truth, signed
truth and strict definedness; a model uses the inherited-reference observed trace.

## Authored expressions and document requests

[`Names`](../ClaferCompiler/Frontend/Behavioral/Names.lean) resolves nearest
captured locals, contextual fields, enclosing scopes and unique global names.
Field selection reuses the static independent `Field`/`Global` predicates;
reference ownership uses the behavioral structural analysis. A reference cycle
without a reachable target field still permits unique global-name lookup.
The reserved absolute name `root` denotes the synthetic root singleton in every
lexical context; nested `this` still denotes the attached owner. Its checked
`Names.Name.root` rule reuses the existing object collection and `SetExpr.root` semantics.
`root.A` uses ordinary navigation and observes the top-level field at the current
evaluation time. Capturing `root` keeps its singleton identity while later
navigation observes the later field. `root` cannot name a declaration, binder or
relative child. `this.parent`
retains direct fixed-identity navigation, while navigation from an observed set
uses an ordinary step. The typed result distinguishes object heads, integer
sets, integer scalars, empty sets, formulas and unexpanded transition chains.
Heterogeneous collections retain all possible head types. Parent navigation on
a parentless abstract view uses the actual parents of its concrete realizations;
fixed-type filtering retains captured identities even when they are absent.
Empty collections remain polymorphic during navigation. Unary relation
restrictions `<:` and `:>` intersect their operands.
Implicit value conversion performs one inherited dereference. Arithmetic then
uses D3 finite-set coercion, while presence and cardinality inspect heads.

[`Expressions.synthAt`](../ClaferCompiler/Frontend/Behavioral/Expressions.lean)
composes these values with the existing partial primitives, capture plans and
surface reductions. It preserves negation until normalization. A chain is retained
until its enclosing formula is needed, so only its first source is conditional.
All thirty pattern/scope cells and Boolean conditionals use their accepted
reductions. Scalar and collection conditionals remain within value terms, with
strict condition and branch definedness. For example, `1 / (if p then 1 else 0)`
retains one selected denominator; distributing division over both branches would
change its domain. A condition inside a value uses raw truth behind the primitive
observation barrier. A conditional quantifier domain stays inside its binder.
Partial navigation propagates undefinedness, including selection of `noclafer`
from a partial input. `let` captures a complete collection; grouped quantifiers resolve
the domain before introducing names and retain the hidden domain slot.
`sum`/`product` split syntactic union operands into separate occurrence folds,
using strict singleton target extraction per head. Filtered comprehension
aggregates `sum v : D where P | e` and `product v : D where P | e` (with
contextual `where`, retaining existing declaration names and unary `sum`/`product`
forms) bind `v` over the finite domain `D` in `P` and `e` and elaborate to
`Expression.Integer.filteredFold`; because the body `e` parses at `E16`,
conditional bodies (`if ... then ... else ...`) must be parenthesized. Ordinary arithmetic instead
coerces the distinct target set. Missing values remain partial operations.
`Operands` independently specifies syntactic union splitting; each successful
`operandsAt` result carries its source derivation. Insufficient traversal fuel
produces a diagnostic and cannot collapse an unvisited union subtree into one
occurrence family. Aggregate rules combine this splitting with strict extraction
and occurrence-preserving upstream folds.

[`parseAndElaborate`](../ClaferCompiler/Frontend/Behavioral/Elaborate.lean) runs
parsing, declaration/modifier binding and expression elaboration for every
property and generated header equation/transition. Its result retains the source
document and full occurrence inventories, with body vectors indexed by their
lengths. `Elaborated.model` separates assertions from constraints and appends
header constraints. `authored_owner` proves that each emitted authored property
retains its source owner, kind, body slot and span. Expression correspondence is
established separately by `Expressions.elaborate_sound`.

`Elaborated.check` selects one authored assertion and rejects an out-of-range
assertion index. `Elaborated.checkAll` builds a `.checkAll` batch request over
every authored assertion in assertion index order
(`0 .. assertions.length - 1`, matching `model.assertions` / owner declaration
order), yielding the vacuous empty batch `[]` when the model has no assertions.
`Elaborated.checkBatch` builds a `.checkAll` request from a caller-chosen list
of assertion indices: it admits the empty batch `[]`, preserves caller order and
permits duplicate indices (which are semantically idempotent under conjunction),
and rejects any out-of-range index with `behavioral.assertion-index`.
`Elaborated.run` resolves additional scenario constraints against the same
declaration table, retaining their caller-selected attachment and authored
anchors. It rejects assertions in scenario input instead of promoting them to
constraints. Scenario objects must already be declared in the model. These APIs
construct requests; they do not execute a target solver or widen the static CLI.

The [native source tests](../tests/test_behavioral_elaboration.py) cover all thirty
pattern/scope forms, guarded chains, inherited integer references, repeated
aggregate operands, shadowing, captures, direct versus observed `this`, strict
undefined operands, header attachments, checks/runs and located diagnostics.
The independent [`Elaborates`](../ClaferCompiler/Frontend/Behavioral/ExpressionRules.lean)
judgment covers every authored expression constructor. Its premises use separate
name, coercion, unary/binary, conditional, aggregate, chain and pattern rules;
none assumes a successful invocation of the synthesizer. `certifiedAt` returns
an erased derivation, and `elaborate_sound` relates successful formula synthesis
to that judgment. The [`Source` bridge](../ClaferCompiler/SemanticsBridge/Behavioral/Source.lean)
provides `elaborate_agrees` and `normalized_agrees`, composing source derivations,
partial observations and executable signed normalization. Pattern, transition
and grouped-binder interpretation theorems connect the reductions to the pinned
independent meanings. Parsing and native execution remain tested boundaries;
these proofs do not establish target encoding or full-profile qualification.

## Literal empty navigation and successful warnings

The behavioral source policy `literal-empty-navigation/1` selects a parsed dot
chain rooted at the literal `noclafer`. Parentheses may enclose the root or any
subchain; tails contain navigation names and dots, including `parent`, `dref`
and unknown or ambiguous names. For example, `noclafer.dref.unknown` and
`(noclafer).(missing.parent)` elaborate as the unary empty literal without tail
lookup. Primitive extent names `int`/`integer` remain excluded. Arithmetic,
Boolean and temporal tails use ordinary elaboration and admission; malformed
syntax still fails parsing. A computed empty collection is not this literal rule.
The [static policy](constraints.md#empty-collection-literal) retains its lookup checks.

`NamePath`, `EmptyPath` and `EmptyNavigation` in
[`ExpressionCore`](../ClaferCompiler/Frontend/Behavioral/ExpressionCore.lean)
define the syntax independently. Their bounded decisions carry positive or negative derivations;
exhaustion is a diagnostic and cannot select the ordinary dot rule. `Elaborates.emptyNavigation` reuses `Names.Name.empty` or
`emptyRelative`; the ordinary dot rule excludes this case. `certifiedAt` therefore
preserves its source correspondence. With an enclosing navigation cursor, the
result intersects that cursor with unary empty, retaining partiality. No declaration,
edge, binary empty or integer value is fabricated. Existing expression preservation
theorems apply to these existing terms; they do not prove parser correctness.

[`Warnings`](../ClaferCompiler/Frontend/Behavioral/Warnings.lean) reports
`behavioral.empty-navigation` once per maximal rewritten chain and
`behavioral.redundant-expression` for identical operands of `=`, `!=`, `--`, `**`.
Identity here is a sufficient syntactic check in the same lexical/cursor context:
source positions and parentheses are ignored, while names, binders and operators
are retained. It does not attempt alias or alpha equivalence. All four operations
retain their ordinary IR and strict definedness; warnings never assert totality
or satisfiability. Traversal uses authored properties and header operands, so
inheritance and generated header constraints do not duplicate messages.

`parseAndElaborateReport` adds a successful `Report` containing the original
`ParsedModel` and warnings in source order. Existing `parseAndElaborate` and error
results are unchanged. This API checks elaboration, not range admission;
[`compileReport`](behavioral-source.md#successful-warning-protocol) reports only
after successful full compilation. Warning collection and source locations are
tested behavior, separate from the kernel-checked elaboration relation.

Reuse: the existing `Names` empty rules, source spans, `Constraints.errorAt`,
the existing `Nat.rec` traversal pattern, `Option`, `List.mergeSort` and
list/string equality supply
the implementation. Static `Syntax.EmptyUnary` cannot consume the separate
behavioral AST. A delimited prefix list of constructor/name/operator tokens suffices for syntactic identity;
no dependent IR equality engine or generic diagnostic framework is needed.
The pinned Lean code generator does not compile the nested `Expr.rec` directly;
ordinary nested structural recursion and derived expression equality generate
helpers excluded by the project's audit. These traversals therefore reuse
`Nat.rec` with the existing source-size allocation. A recognizer must return a
checked decision before elaboration continues; syntax comparison requires two
successful prefix encodings and never equates exhausted results. Warning traversal
uses authored documents whose syntax depth is bounded by their source size.
No new runtime/proof dependency or license cost is introduced. The
[immutable source disposition](sources.md#behavioral-empty-navigation-and-warnings)
records the Haskell/Alloy boundary. Native term tests, warning protocol tests and
exact source/Haskell/Alloy observations cover both successful and rejected cases.

## Whole-expression range obligations

[`Expression.Ranges.analyze`](../ClaferCompiler/IR/Behavioral/Ranges.lean) takes
an explicit width, structural observation budgets, capture estimates and traversal
budget. Success carries an erased derivation from the independent
[`FormulaBound`](../ClaferCompiler/IR/Behavioral/RangeRules.lean) constructor rules.
It checks both conditional branches, every Boolean operand, temporal subformulas,
and binder bodies even when their domains are empty. Fold bounds retain repeated
syntactic operands and check the C6 prefix-inclusive sum/product ranges;
filtered comprehension folds (`filteredFold`) additionally check the filter
formula and body integer under the singleton element context and include the
neutral fold identity (`0` for `sum`, `1` for `product`) via `guardedRange`. Quantified
locals have singleton budgets; `let` captures retain the complete domain budget.
All intermediate scalar ranges must fit the selected width; division and remainder
exclude possible zero divisors. Insufficient traversal fuel is a diagnostic.

The pass never uses constraint truth. Its inputs must uniformly bound extents,
context/root observations and complete step images across times; interval bounds
apply to integer members without asserting that an observation is integer-typed
or defined. C6 supplies the local semantic range theorems. This pass proves the
composition of the checking obligations, not the validity of caller-supplied
structural budgets. The [full encoding](behavioral-encoding.md#full-profile-proof-components)
discharges those scope premises from actual structural and bound facts and
connects the checked ranges to recursive expression preservation. In particular, a finite
budget cannot replace arbitrary infinite or noninteger observations with a finite
integer universe. Native regressions reject overflow under false guards, in
unselected branches, in vacuous/grouped bodies and across repeated fold operands.
Successful IR construction alone does not perform this scope-dependent range check.

`Correctness.Behavioral.Full.elaborate_source` recovers the independent
`FormulaElaborates` derivation for every authored property and `HeaderElaborates`
derivation for every generated initializer/transition from successful
`elaborate`. Its inventory is indexed by the source properties and headers.
The vector traversal proof reuses Lean's `Vector.ofFnM_succ`; declaration
correspondence and modifier spellings retain their existing certificates.

## Reuse and evidence

The existing lexer supplies Latin-1 scanning, comments, original spans and typed
diagnostics. `lexWith` parameterizes its exclusion predicate; static `lex` and
`lexStep` retain their exact policy. Existing `Cursor`, `StateT`, layout helpers,
cardinality parsing and `Nat.repeat` supply the parser framework. A separate AST
retains constructs which the static AST cannot represent. Std containers suffice;
Parsec's partial `many` and a new BNFC runtime dependency would not meet the
existing audit and native import boundaries. No package or license dependency is
added.

The source grammar and `Desugarer.hs` at the pinned Haskell candidate were checked
for categories, arrows, enum placement, modifier lists and syntax erasure. The
accepted upstream `Patterns`, `Transitions` and `Modifiers` equations are adapted
with MIT attribution in the runtime module; their mathematical meanings remain
upstream. Existing compiler normalization is generalized, preserving its original
specialization. `PrimitiveExpression` supplies the primitive constructors;
`StaticObservation`/`CapturedStatic` supplies existing relation-expression
interpretation, but its historical extraction and singleton common-domain
agreement cannot replace D3 coercion/folds or arbitrary set captures. The native
C6 arithmetic operations remain available for runtime arithmetic. Grouped counting
uses the generic atom interface because repeated unary counts and Boolean
rewriting before signed normalization are unsound. No trace evaluator or new
library is introduced by that interpretation.
Binder plans reuse `Vector`, `Fin`, the existing reserved-name policy and checked
`Nat.rec` traversal. A hidden domain capture avoids introducing a separate syntax
renaming framework. The header adapter follows the accepted production initializer contract;
its distinct AST and attachment provenance
prevent passing temporal expressions through the static parser or resolver.
`PrimitiveExpression` lacks partial-navigation and value-conditional constructors;
`Expression` composes its operations with upstream `Step.image`, integer
coercion/extraction and strict conditional selection. Existing `FormulaF` and its
normalizer supply all formula operations. The static range analyzer cannot
represent temporal conditions, arbitrary set captures or occurrence folds, so the
range pass reuses its `Interval` and the C6 range calculations over this expression
family. It introduces no native trace evaluator.

Proof-carrying traversals reuse Lean `MonadAttach`, `List.mapM`, `Option.mapM`,
`Option.Rel` and the standard length/zip list interface. Small checked lemmas
connect successful traversals to position-preserving relations. Batteries
`List.Forall₂` was considered, but the native import contract excludes Batteries;
its transitive presence through proof libraries does not authorize runtime use.
Mutually recursive source list/option judgments are required by Lean's positivity check when lexical contexts
vary; conversion lemmas connect them to the traversal relations. No package or
license dependency is added. All proof-only upstream observations remain outside the native closure.
The [source register](sources.md#behavioral-frontend-sources) records exact pins.

[Native parser tests](../tests/test_behavioral_parser.py) check all pattern/scope
cells, anchors/signs, every pair of infix operators, arrows/chains, multiple/disjoint
binders, modifier order/repetition, attachment shape, layout, byte spans and typed
failures. The live pinned exporter checks representative syntax. The current reference accepts `let`; historical `LetExp` failures remain
tied to their original comparison profiles. Successful parsing alone does not
establish agreement with captured-value meaning. [Native reduction tests](../tests/test_behavioral_surface.py) exercise
guard placement, both corrected expansions and distinct reference views without
proof imports. The kernel-checked
[binder counterexample](../tests/BehavioralSurface.lean) demonstrates that tuple
uniqueness differs from naive nested uniqueness. Grouped binders use Alloy's
complete ordered assignments: `one` counts exactly one satisfying assignment,
`lone` at most one, and `no` excludes every satisfying assignment. `disj`
restricts those assignments to distinct identities; it does not identify
permutations. Explicitly nested quantifiers retain their authored meaning.
The shared domain is resolved before introducing the group's variables. Counting
must preserve the accepted raw-body barrier and strict definedness; ordinary
repeated unary `one`, `lone` or `no` is not a valid elaboration. The upstream
unary definitions remain unchanged. The source register records the agreement
between Alloy, the Haskell translation and the papers. The general binder bridge
checks the composition; the upstream unary definitions remain unchanged.

[Native declaration tests](../tests/test_behavioral_declarations.py) cover enum
finality, both modifier orders, repetitions/inheritance, retained header
expressions and property ownership. [Native primitive tests](../tests/test_behavioral_primitive.py)
exercise the original-domain retention and grouped raw-body barrier without
proof imports. [Kernel examples](../tests/BehavioralPrimitive.lean) distinguish
joint uniqueness and disjoint ordered assignments from incorrect alternatives.
[Native binder tests](../tests/test_behavioral_binders.py) exercise shared-domain
capture, disjoint exclusions, outer captures, nested shadowing and joint counts.

Grammar recognition and token/AST correspondence remain tested boundaries.
Independent semantic review and source-matched qualification are required for C7
acceptance; this API inventory does not grant that acceptance.

The separately selected `behavioral-rich-core/1` parser adds [past operators](past.md).
`behavioral-abstract-multiplicity/1` also selects that syntax and the
[aggregate abstract-bound lowering](abstract-multiplicity.md).
[Rich export](rich-core.md) retains resolved operation graphs and explicit initializer
clocks. Successful reporting warns about distinct literal unions on concrete,
at-most-one reference declarations, including inherited references; it does not reject those concrete models.

[Core export](rich-core.md#finality-lowering) materializes the complete effective
modifier expansion before erasing modifier declarations. Rich source retains the
authored modifiers; core replay uses ordinary constraints and does not need rich
provenance to interpret finality.

## Explicit initializer clocks

Select `behavioral-initializer-clocks/1` in the behavioral bounds document. This
extends the [aggregate multiplicity profile](abstract-multiplicity.md). In a
declaration header, the initializer follows the optional local multiplicity.

```ebnf
initializer = "=" expression | ":=" [ "each" | "together" ] expression ;
```

The clock keyword applies to the entire right-hand expression, including a
union or conditional. The new profile reserves both words in identifier
positions. All earlier profiles retain their identifier spellings. The quantifier
`all` keeps its existing grammar. An explicit choice belongs to this initializer
alone, including in a model with no other temporal syntax.

| Form | Time and scope of the equation |
| --- | --- |
| `:= each e` | At every birth of a head, its single target equals the complete RHS evaluated in the original declaration context. |
| `:= together e` | At each birth of the original enclosing parent, the target image of its entire declaration fiber equals the RHS. For a parentless abstract, compare the global image at time zero. |
| `:= e` | Use the existing shorthand and static-first selection. A parentless abstract with an authored bound other than `0..*` requires an explicit clock. |
| `= e` | Use the existing guarded every-live equation. |

Both clocks admit finite and unbounded multiplicities. The abstract per-head
form requires independent evidence of an at-most-one RHS. A concrete plural
`:= each 1, 2` is admitted and rejects every active head, even on a constant
trace. An empty view at a collection check, or the absence of a head birth,
imposes no RHS definedness obligation. Refinements keep each inherited equation,
its original clock, RHS frame and collection scope, alongside any own equation.

For example, with `abstract Val -> integer 0..3 := together 1`, a globally empty
initial collection passes and a later first head may have value `7`. Substituting
`each` rejects that birth. The aggregate bound still applies in every state.

The [upstream classification and lowering contract](https://github.com/kbak/clafer-semantics/blob/1749f3e62c22fc3903145897681d14c36169bdf5/docs/behavioral-initializers.md)
supplies the independent meaning. The pinned Haskell rich/core grammar has an
initializer operator and RHS, with no explicit selection. The compiler extends
its existing token parser and native classifier and reuses its certified guarded
formula expansion, rich re-elaboration and core decoder. Lean/Std provides the
optional selection and finite case analysis. The extension adds no runtime
dependency or license obligation.

`classifies_production` relates successful classification to upstream
`Structure.elaborate` with the same selection, origin and RHS. For a valid
structural trace and a coherent inherited reference owner, `body_meaning`
identifies the generated attachment with upstream `Meaning`. The target
[expression preservation theorem](../ClaferCompiler/Correctness/Behavioral/Full/ExpressionsCorrectness.lean)
covers this same formula, its guarded domain and both signs under successful
range-checked lowering, model and lexical representation, and sufficient fuel.
The [exact lasso cases](../tests/behavioral_initializer_cases.py) distinguish
inactive, undefined and false observations. Inferring the clock of an inherited
plural declaration from its bound admits a late birth that its authored
per-instance equation rejects.
