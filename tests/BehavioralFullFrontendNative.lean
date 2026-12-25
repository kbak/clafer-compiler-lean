module

public import tests.BehavioralFullTemporalNative

@[expose] public section
namespace ClaferCompiler.Tests.BehavioralFullFrontend
open Backend.Alloy
open Behavioral.Full

def declaration (p : Frontend.Behavioral.ParsedModel) (name : String) :
    Except String (Fin p.elaborated.declarations.resolved.count) := do
  let some d := (List.finRange p.elaborated.declarations.resolved.count).find?
    (fun d => (p.elaborated.model.structural.core.structural.get d).name == name)
    | throw ("missing " ++ name)
  return d

/-- Both traces keep one live literal at every instant. Only replacement of its
fixed identity distinguishes the dynamic enum's generated `final` modifier. -/
def enumLiteral (replace : Bool) : Except String Temporal.Module := do
  let parsed ← BehavioralFull.parsed "enum Colour = Red | Blue\n"
  let model := parsed.elaborated.model
  let v := model.structural
  let red ← declaration parsed "Red"
  let blue ← declaration parsed "Blue"
  let bounds : Bounds := {
    declarations := [((v.core.structural.get red).id, ⟨2, true⟩),
      ((v.core.structural.get blue).id, ⟨1, true⟩)],
    objects := 4, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 0⟩ }
  let out ← (compile ⟨model, .run []⟩ bounds 512).mapError (·.code)
  let first := Temporal.Rel.var 1
  let second := Temporal.Rel.var 0
  let pins := Temporal.Formula.exists_ (directPool red)
    (.exists_ (.diff (directPool red) (.var 0))
      (Expressions.all [.equal (head v red) first,
        .unary .after (.unary .always (.equal (head v red) (if replace then second else first)))]))
  return { out.module.raw with facts := out.module.raw.facts ++ [pins] }

/-- Two live owners each have at most one child. With one child, exactly one
owner violates the authored nested assertion; with two, every owner satisfies it.
The frontend check API selects the assertion without negating its source body. -/
def nestedAssertion (allOwners : Bool) : Except String Temporal.Module := do
  let parsed ← BehavioralFull.parsed "P 2..2\n  A ?\n  assert [some A]\n"
  let v := parsed.elaborated.model.structural
  let parentDecl ← declaration parsed "P"
  let child ← declaration parsed "A"
  let children := if allOwners then 2 else 1
  let bounds : Bounds := {
    declarations := [((v.core.structural.get parentDecl).id, ⟨2, true⟩),
      ((v.core.structural.get child).id, ⟨children, true⟩)],
    objects := 3 + children, bitwidth := 4, minSteps := 1, maxSteps := 1, values := some ⟨0, 0⟩ }
  let request ← (parsed.elaborated.check 0).mapError (·.code)
  let out ← (compile request bounds 512).mapError (·.code)
  let pins := Temporal.Formula.unary .always (.equal (head v child) (pool v child))
  return { out.module.raw with facts := out.module.raw.facts ++ [pins] }

/-- The mandatory value is continuously live, starts at the declared value, and
is independently pinned thereafter. A later change violates the equation even
though the birth value satisfied it. -/
def equation (change : Bool) : Except String Temporal.Module := do
  let parsed ← BehavioralFull.parsed "P\n  value -> int = 0\n"
  let model := parsed.elaborated.model
  let v := model.structural
  let parentDecl ← declaration parsed "P"
  let value ← declaration parsed "value"
  let bounds : Bounds := {
    declarations := [((v.core.structural.get parentDecl).id, ⟨1, true⟩),
      ((v.core.structural.get value).id, ⟨1, true⟩)],
    objects := 3, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let out ← (compile ⟨model, .run []⟩ bounds 512).mapError (·.code)
  let scalar := fun z => Temporal.Formula.subset (.product (head v value) (.integer z)) (.values 0)
  let pins := Expressions.all [scalar 0,
    .unary .after (.unary .always (scalar (if change then 1 else 0)))]
  return { out.module.raw with facts := out.module.raw.facts ++ [pins] }

/-- A mandatory scalar child uses the guaranteed-singleton `exists_` capture
fast path across temporal operators, preserving exact equality of the captured
value against the next state. -/
def singletonLetWith (source : String) (change : Bool) : Except String Temporal.Module := do
  let parsed ← BehavioralFull.parsed source
  let model := parsed.elaborated.model
  let v := model.structural
  let car ← declaration parsed "Car"
  let speed ← declaration parsed "speed"
  let bounds : Bounds := {
    declarations := [((v.core.structural.get car).id, ⟨1, true⟩),
      ((v.core.structural.get speed).id, ⟨1, true⟩)],
    objects := 3, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let out ← (compile ⟨model, .run []⟩ bounds 512).mapError (·.code)
  let scalar := fun z => Temporal.Formula.subset (.product (head v speed) (.integer z)) (.values 0)
  let pins := Expressions.all [scalar 0,
    .unary .after (.unary .always (scalar (if change then 1 else 0)))]
  return { out.module.raw with facts := out.module.raw.facts ++ [pins] }

def singletonLet (change : Bool) : Except String Temporal.Module :=
  singletonLetWith "Car\n  speed -> int\n  [let s = speed.dref in X (speed.dref = s)]\n" change

/-- Multi-assertion batch check combining a root assertion and a nested assertion.
When all assertions hold, the conjunction check is UNSAT; when any nested owner
fails one assertion, the batch check is SAT. -/
def batchMixedOwners (allHold : Bool) : Except String Temporal.Module := do
  let source := if allHold then
      "P 2..2\n  A\n  assert [some A]\nassert [some P]\n"
    else
      "P 2..2\n  A ?\n  assert [some A]\nassert [some P]\n"
  let parsed ← BehavioralFull.parsed source
  let v := parsed.elaborated.model.structural
  let parentDecl ← declaration parsed "P"
  let child ← declaration parsed "A"
  let bounds : Bounds := {
    declarations := [((v.core.structural.get parentDecl).id, ⟨2, true⟩),
      ((v.core.structural.get child).id, ⟨2, false⟩)],
    objects := 5, bitwidth := 4, minSteps := 1, maxSteps := 1, values := some ⟨0, 0⟩ }
  let out ← (compile parsed.elaborated.checkAll bounds 512).mapError (·.code)
  return out.module.raw

/-- Batch check preserving strict definedness (D3): `sum x = 0 || some P` has an
unconditionally true disjunct (`some P`), so a counterexample exists iff the
quantified `v` head dies before the next step, making `sum x`'s scalar extraction
undefined. When `v` is mandatory, both assertions hold (UNSAT). -/
def batchStrictDefinedness (mandatory : Bool) : Except String Temporal.Module := do
  let source := if mandatory then
      "P\n  v -> int\n  assert [initially (all x : v | X (sum x = 0 || some P))]\nassert [some P]\n"
    else
      "P\n  v -> int ?\n  assert [initially (all x : v | X (sum x = 0 || some P))]\nassert [some P]\n"
  let parsed ← BehavioralFull.parsed source
  let v := parsed.elaborated.model.structural
  let parentDecl ← declaration parsed "P"
  let valueDecl ← declaration parsed "v"
  let bounds : Bounds := {
    declarations := [((v.core.structural.get parentDecl).id, ⟨1, true⟩),
      ((v.core.structural.get valueDecl).id, ⟨1, false⟩)],
    objects := 3, bitwidth := 3, minSteps := 2, maxSteps := 2, values := some ⟨0, 0⟩ }
  let out ← (compile parsed.elaborated.checkAll bounds 512).mapError (·.code)
  return out.module.raw

/-- Batch check preserving T2 parent cancellation across mixed root and nested
owners: `C` is nested under `P` and asserts `X (some A)`. When `C`'s parent `P`
dies at step 1 (`[X no P]`), `C`'s temporal obligation cancels vacuously so the
batch holds (UNSAT); when `P` survives (`[X some P]`), `A` may be absent and
yield a counterexample (SAT). -/
def batchParentCancellation (parentDies : Bool) : Except String Temporal.Module := do
  let stepFact := if parentDies then "[X no P]\n" else "[X some P]\n"
  let source := "P ?\n  C ?\n    A ?\n    assert [X (some A)]\n[initially some P]\n" ++ stepFact ++
    "assert [initially some P]\n"
  let parsed ← BehavioralFull.parsed source
  let v := parsed.elaborated.model.structural
  let parentDecl ← declaration parsed "P"
  let midDecl ← declaration parsed "C"
  let child ← declaration parsed "A"
  let bounds : Bounds := {
    declarations := [((v.core.structural.get parentDecl).id, ⟨1, false⟩),
      ((v.core.structural.get midDecl).id, ⟨1, false⟩),
      ((v.core.structural.get child).id, ⟨1, false⟩)],
    objects := 4, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 0⟩ }
  let out ← (compile parsed.elaborated.checkAll bounds 512).mapError (·.code)
  return out.module.raw

/-- An empty assertion batch `[]` emits `check { true }` and holds vacuously
(UNSAT) even when the model is satisfiable and has a failing unselected assertion. -/
def batchEmpty : Except String Temporal.Module := do
  let parsed ← BehavioralFull.parsed "P\n  A ?\n  assert [some A]\n"
  let v := parsed.elaborated.model.structural
  let parentDecl ← declaration parsed "P"
  let child ← declaration parsed "A"
  let bounds : Bounds := {
    declarations := [((v.core.structural.get parentDecl).id, ⟨1, true⟩),
      ((v.core.structural.get child).id, ⟨1, false⟩)],
    objects := 3, bitwidth := 4, minSteps := 1, maxSteps := 1, values := some ⟨0, 0⟩ }
  let request ← (parsed.elaborated.checkBatch []).mapError (·.code)
  let out ← (compile request bounds 512).mapError (·.code)
  return out.module.raw

-- [utest->req~compiler-full-behavioral-correctness~1]
-- [utest->req~compiler-behavioral-property-commands~1]
-- [utest->req~compiler-behavioral-elaboration~1]
-- [utest->req~compiler-behavioral-partial-lowering~1]
def cases : Except String (List (String × Bool × Temporal.Module)) := do
  let inheritedInitial := "abstract Parent\n  initial flag ?\np : Parent ?\n"
  let inheritedFinal := "abstract Parent\n  final flag ?\np : Parent ?\n"
  let optionalLet := "P\n  flag ?\n  [initially (let x = flag in X (no x))]\n"
  let dyingOwnerLet := "Car ?\n  speed\n  [X (let s = speed in X (no s))]\n"
  let chainedLet := "Car\n  speed -> int\n  [let x = speed in let y = x.dref in X (speed.dref = y)]\n"
  let quantSingletonLet := "Car 1..2\n  speed -> int\n[all c : Car | let s = c.speed.dref in X (c.speed.dref = s)]\n"
  let alwaysRootLet := "Car\n  speed -> int\n[G (let s = Car.speed.dref in X (Car.speed.dref = s))]\n"
  let staticFinalInt := "final Car\n  final speed -> int\n"
  let present := [true, true]
  let absent := [false, false]
  let missing := [true, false]
  return [
    ("full-frontend-inherited-initial-rebirth", true,
      ← BehavioralFullTemporal.pinned inheritedInitial ["p", "flag"] [present, absent, present]),
    ("full-frontend-inherited-initial-missing-rebirth", false,
      ← BehavioralFullTemporal.pinned inheritedInitial ["p", "flag"] [present, absent, missing]),
    ("full-frontend-final-parent-gap", true,
      ← BehavioralFullTemporal.pinned inheritedFinal ["p", "flag"] [present, absent, missing]),
    ("full-frontend-final-parent-continuous", false,
      ← BehavioralFullTemporal.pinned inheritedFinal ["p", "flag"] [present, missing]),
    ("full-frontend-enum-fixed-literal", true, ← enumLiteral false),
    ("full-frontend-enum-replaced-literal", false, ← enumLiteral true),
    ("full-frontend-nested-assertion-all-owners", false, ← nestedAssertion true),
    ("full-frontend-nested-assertion-one-owner-fails", true, ← nestedAssertion false),
    ("full-frontend-batch-mixed-all-hold", false, ← batchMixedOwners true),
    ("full-frontend-batch-mixed-nested-fails", true, ← batchMixedOwners false),
    ("full-frontend-batch-definedness-mandatory", false, ← batchStrictDefinedness true),
    ("full-frontend-batch-definedness-optional-fails", true, ← batchStrictDefinedness false),
    ("full-frontend-batch-cancellation-parent-dies", false, ← batchParentCancellation true),
    ("full-frontend-batch-cancellation-parent-lives", true, ← batchParentCancellation false),
    ("full-frontend-batch-empty-vacuous", false, ← batchEmpty),
    ("full-frontend-equation-always", true, ← equation false),
    ("full-frontend-equation-later-change", false, ← equation true),
    ("full-frontend-singleton-let-stable", true, ← singletonLet false),
    ("full-frontend-singleton-let-changed", false, ← singletonLet true),
    ("full-frontend-chained-let-stable", true, ← singletonLetWith chainedLet false),
    ("full-frontend-chained-let-changed", false, ← singletonLetWith chainedLet true),
    ("full-frontend-quant-singleton-let-stable", true, ← singletonLetWith quantSingletonLet false),
    ("full-frontend-quant-singleton-let-changed", false, ← singletonLetWith quantSingletonLet true),
    ("full-frontend-always-root-singleton-let-stable", true, ← singletonLetWith alwaysRootLet false),
    ("full-frontend-always-root-singleton-let-changed", false, ← singletonLetWith alwaysRootLet true),
    ("full-frontend-static-final-int-stable", true, ← singletonLetWith staticFinalInt false),
    ("full-frontend-static-final-int-changed", false, ← singletonLetWith staticFinalInt true),
    ("full-frontend-optional-let-absent-initial", true,
      ← BehavioralFullTemporal.pinned optionalLet ["P", "flag"] [[true, false], [true, true]]),
    ("full-frontend-optional-let-present-initial", false,
      ← BehavioralFullTemporal.pinned optionalLet ["P", "flag"] [[true, true], [true, false]]),
    ("full-frontend-dying-owner-let-empty", true,
      ← BehavioralFullTemporal.pinned dyingOwnerLet ["Car", "speed"] [present, absent]),
    ("full-frontend-dying-owner-let-live", false,
      ← BehavioralFullTemporal.pinned dyingOwnerLet ["Car", "speed"] [present, present]),
    ("full-frontend-non-temporal-let-present", true,
      ← BehavioralFullTemporal.pinned "A ?\n[let a = A in some a]\n" ["A"] [[true]]),
    ("full-frontend-non-temporal-let-absent", false,
      ← BehavioralFullTemporal.pinned "A ?\n[let a = A in some a]\n" ["A"] [[false]]),
    ("full-frontend-rigid-root-let", true,
      ← BehavioralFullTemporal.pinned "A ?\n[let r = root in X (r = root)]\n" ["A"] [[true], [false]])]

end ClaferCompiler.Tests.BehavioralFullFrontend
