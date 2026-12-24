module

public import tests.BehavioralFullNative

@[expose] public section
namespace ClaferCompiler.Tests.BehavioralFullModifiers
open Backend.Alloy
open Behavioral.Full

inductive Change where
  | swap | replaceHead | addOccurrence | gap

/-- Bind two fixed head identities once, independently of their changing live
membership and scalar values. Integer targets avoid conflating head identities
with the shared target image. -/
def pinned (modifiers : String) (change : Change) (inherited : Bool := false) : Except String Temporal.Module := do
  let card := match change with | .swap => "2..2" | .replaceHead => "1..1" | .addOccurrence => "1..2" | .gap => "*"
  let source := if inherited then "abstract " ++ modifiers ++ " R ->> int\nr : R " ++ card ++ "\n"
    else modifiers ++ " r ->> int " ++ card ++ "\n"
  let parsed ← BehavioralFull.parsed source
  let model := parsed.elaborated.model
  let v := model.structural
  let some d := (List.finRange parsed.elaborated.declarations.resolved.count).find?
    (fun d => (v.core.structural.get d).name == "r") | throw "missing reference"
  let bounds : Bounds := {
    declarations := [((v.core.structural.get d).id, ⟨2, true⟩)], objects := 3,
    bitwidth := 3, minSteps := 3, maxSteps := 3, values := some ⟨0, 1⟩ }
  let out ← (compile ⟨model, .run []⟩ bounds 512).mapError (·.code)
  let x := Temporal.Rel.var 1
  let y := Temporal.Rel.var 0
  let both := Temporal.Rel.union x y
  let heads := fun r => Temporal.Formula.equal (head v d) r
  let value := fun r i => Temporal.Formula.subset (.product r (.integer i)) (.values 0)
  let later := fun p => Temporal.Formula.unary .after (.unary .always p)
  let assignments := match change with
    | .swap => Expressions.all [heads both, value x 0, value y 1,
        later (Expressions.all [heads both, value x 1, value y 0])]
    | .replaceHead => Expressions.all [heads x, value x 0,
        later (Expressions.all [heads y, value y 0])]
    | .addOccurrence => Expressions.all [heads x, value x 0,
        later (Expressions.all [heads both, value both 0])]
    | .gap => Expressions.all [heads x, value x 0,
        .unary .after (heads (.empty .unary)),
        .unary .after (.unary .after (.unary .always (Expressions.all [heads x, value x 1])))]
  let pins := Temporal.Formula.exists_ (directPool d)
    (.exists_ (.diff (directPool d) (.var 0)) assignments)
  return { out.module.raw with facts := out.module.raw.facts ++ [pins] }

def findDecl (v : IR.BehavioralStructural.Validated k) (name : String) : Except String (Fin k) :=
  match (List.finRange k).find? (fun d => (v.core.structural.get d).name == name) with
  | some d => .ok d
  | none => .error s!"missing declaration {name}"

def checkStatic (label : String) (cond : Bool) : Except String Unit :=
  if cond then .ok () else .error s!"static-finality invariant failed: {label}"

def staticFinalityCases : Except String (List (String × Bool × Temporal.Module)) := do
  -- 1. All-static feature chain: non-var live, zero modifier obligations, zero liveness facts.
  let p1 ← BehavioralFull.parsed "final A 1..1\n  final B ?\n"
  let m1 := p1.elaborated.model
  let v1 := m1.structural
  let dA1 ← findDecl v1 "A"
  let dB1 ← findDecl v1 "B"
  checkStatic "all-static-flag" (allStatic v1 m1.modifiers)
  checkStatic "all-static-live-nonvar" ((schemaFor v1 m1.modifiers).mutableFields[1]? == some false)
  checkStatic "all-static-obligations-empty" ((compiledObligations v1 m1.modifiers).isEmpty)
  checkStatic "all-static-liveness-empty" ((staticLivenessFacts v1 m1.modifiers).isEmpty)
  let b1 : Bounds := {
    declarations := [((v1.core.structural.get dA1).id, ⟨1, false⟩),
      ((v1.core.structural.get dB1).id, ⟨1, false⟩)],
    objects := 3, bitwidth := 3, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let c1 ← (compile ⟨m1, .run []⟩ b1 512).mapError (·.code)
  let b1Stable := Temporal.Formula.binary .conj (.mult .some (head v1 dB1))
    (.unary .after (.mult .some (head v1 dB1)))
  let b1Toggle := Temporal.Formula.binary .conj (.mult .some (head v1 dB1))
    (.unary .after (.equal (head v1 dB1) (.empty .unary)))

  -- 2. Mixed static/dynamic model: mutable live, one quantifier-free static liveness fact, zero modifier obligations.
  let p2 ← BehavioralFull.parsed "final A ?\nD ?\n"
  let m2 := p2.elaborated.model
  let v2 := m2.structural
  let dA2 ← findDecl v2 "A"
  let dD2 ← findDecl v2 "D"
  checkStatic "mixed-not-all-static" (!allStatic v2 m2.modifiers)
  checkStatic "mixed-live-var" ((schemaFor v2 m2.modifiers).mutableFields[1]? == some true)
  checkStatic "mixed-one-liveness-fact" ((staticLivenessFacts v2 m2.modifiers).length == 1)
  checkStatic "mixed-obligations-empty" ((compiledObligations v2 m2.modifiers).isEmpty)
  let b2 : Bounds := {
    declarations := [((v2.core.structural.get dA2).id, ⟨1, false⟩),
      ((v2.core.structural.get dD2).id, ⟨1, false⟩)],
    objects := 3, bitwidth := 3, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let c2 ← (compile ⟨m2, .run []⟩ b2 512).mapError (·.code)
  let mixedOk := Expressions.all [.mult .some (head v2 dA2), .mult .some (head v2 dD2),
    .unary .after (.equal (head v2 dD2) (.empty .unary))]
  let mixedBad := Expressions.all [.mult .some (head v2 dA2),
    .unary .after (.equal (head v2 dA2) (.empty .unary))]

  -- 3. Static object reference: non-var rawDeref and zero modifier obligations.
  let p3 ← BehavioralFull.parsed "final T 2..2\nfinal r -> T 1..1\n"
  let m3 := p3.elaborated.model
  let v3 := m3.structural
  let dT3 ← findDecl v3 "T"
  let dR3 ← findDecl v3 "r"
  checkStatic "static-ref-all-static" (allStatic v3 m3.modifiers)
  checkStatic "static-ref-field-nonvar" (staticRefField v3 m3.modifiers dR3)
  checkStatic "static-ref-schema-nonvar" ((schemaFor v3 m3.modifiers).mutableFields[2 + dR3.val]? == some false)
  checkStatic "static-ref-obligations-empty" ((compiledObligations v3 m3.modifiers).isEmpty)
  let b3 : Bounds := {
    declarations := [((v3.core.structural.get dT3).id, ⟨2, true⟩),
      ((v3.core.structural.get dR3).id, ⟨1, true⟩)],
    objects := 4, bitwidth := 3, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let c3 ← (compile ⟨m3, .run []⟩ b3 512).mapError (·.code)
  let refChange := Temporal.Formula.exists_ (directPool dT3)
    (.exists_ (.diff (directPool dT3) (.var 0))
      (.binary .conj (.subset (.product (head v3 dR3) (.var 1)) (rawDeref dR3))
        (.unary .after (.subset (.product (head v3 dR3) (.var 0)) (rawDeref dR3)))))

  -- 4. Inherited abstract finalref with all-static concrete subtypes: non-var rawDeref on abstract owner.
  let p4 ← BehavioralFull.parsed "final T 2..2\nabstract finalref R -> T\nfinal r : R 1..1\n"
  let m4 := p4.elaborated.model
  let v4 := m4.structural
  let dT4 ← findDecl v4 "T"
  let dAbs4 ← findDecl v4 "R"
  let dR4 ← findDecl v4 "r"
  checkStatic "inherited-ref-chain" (staticChain v4 m4.modifiers dAbs4)
  checkStatic "inherited-ref-field-nonvar" (staticRefField v4 m4.modifiers dAbs4)
  checkStatic "inherited-ref-schema-nonvar" ((schemaFor v4 m4.modifiers).mutableFields[2 + dAbs4.val]? == some false)
  checkStatic "inherited-ref-obligations-empty" ((compiledObligations v4 m4.modifiers).isEmpty)
  let b4 : Bounds := {
    declarations := [((v4.core.structural.get dT4).id, ⟨2, true⟩),
      ((v4.core.structural.get dAbs4).id, ⟨1, false⟩),
      ((v4.core.structural.get dR4).id, ⟨1, true⟩)],
    objects := 4, bitwidth := 3, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let c4 ← (compile ⟨m4, .run []⟩ b4 512).mapError (·.code)
  let inhRefChange := Temporal.Formula.exists_ (directPool dT4)
    (.exists_ (.diff (directPool dT4) (.var 0))
      (.binary .conj (.subset (.product (head v4 dR4) (.var 1)) (rawDeref dAbs4))
        (.unary .after (.subset (.product (head v4 dR4) (.var 0)) (rawDeref dAbs4)))))

  -- 5. Dynamic final under dynamic parent: heads obligation retained (gap reset allowed, in-life change rejected).
  let p5 ← BehavioralFull.parsed "D ?\n  final c ?\n"
  let m5 := p5.elaborated.model
  let v5 := m5.structural
  let dD5 ← findDecl v5 "D"
  let dC5 ← findDecl v5 "c"
  checkStatic "dynamic-parent-not-static" (!staticChain v5 m5.modifiers dC5)
  checkStatic "dynamic-parent-keeps-heads-only" ((compiledObligations v5 m5.modifiers).length == 1)
  let b5 : Bounds := {
    declarations := [((v5.core.structural.get dD5).id, ⟨1, false⟩),
      ((v5.core.structural.get dC5).id, ⟨1, false⟩)],
    objects := 3, bitwidth := 3, minSteps := 3, maxSteps := 3, values := some ⟨0, 1⟩ }
  let c5 ← (compile ⟨m5, .run []⟩ b5 512).mapError (·.code)
  let gapReset := Expressions.all [
    .mult .some (head v5 dD5), .mult .some (head v5 dC5),
    .unary .after (.equal (head v5 dD5) (.empty .unary)),
    .unary .after (.unary .after (Expressions.all [.mult .some (head v5 dD5), .equal (head v5 dC5) (.empty .unary)]))]
  let liveDrop := Expressions.all [
    .mult .some (head v5 dD5), .mult .some (head v5 dC5),
    .unary .after (Expressions.all [.mult .some (head v5 dD5), .equal (head v5 dC5) (.empty .unary)])]

  -- 6. finaltarget on dynamic object reference is preserved and catches target changes.
  let p6 ← BehavioralFull.parsed "T 2..2\nfinaltarget r -> T 1..1\n"
  let m6 := p6.elaborated.model
  let v6 := m6.structural
  let dT6 ← findDecl v6 "T"
  let dR6 ← findDecl v6 "r"
  checkStatic "finaltarget-obligation-kept" ((compiledObligations v6 m6.modifiers).length == 1)
  let b6 : Bounds := {
    declarations := [((v6.core.structural.get dT6).id, ⟨2, true⟩),
      ((v6.core.structural.get dR6).id, ⟨1, true⟩)],
    objects := 4, bitwidth := 3, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let c6 ← (compile ⟨m6, .run []⟩ b6 512).mapError (·.code)
  let targetChange := Temporal.Formula.exists_ (directPool dT6)
    (.exists_ (.diff (directPool dT6) (.var 0))
      (.binary .conj (.subset (.product (head v6 dR6) (.var 1)) (rawDeref dR6))
        (.unary .after (.subset (.product (head v6 dR6) (.var 0)) (rawDeref dR6)))))

  return [
    ("full-static-final-chain-stable", true, { c1.module.raw with facts := c1.module.raw.facts ++ [b1Stable] }),
    ("full-static-final-chain-toggle", false, { c1.module.raw with facts := c1.module.raw.facts ++ [b1Toggle] }),
    ("full-static-final-mixed-dynamic", true, { c2.module.raw with facts := c2.module.raw.facts ++ [mixedOk] }),
    ("full-static-final-mixed-mutate", false, { c2.module.raw with facts := c2.module.raw.facts ++ [mixedBad] }),
    ("full-static-final-objref-change", false, { c3.module.raw with facts := c3.module.raw.facts ++ [refChange] }),
    ("full-static-final-inhref-change", false, { c4.module.raw with facts := c4.module.raw.facts ++ [inhRefChange] }),
    ("full-static-final-dynamic-gap", true, { c5.module.raw with facts := c5.module.raw.facts ++ [gapReset] }),
    ("full-static-final-dynamic-drop", false, { c5.module.raw with facts := c5.module.raw.facts ++ [liveDrop] }),
    ("full-static-final-target-change", false, { c6.module.raw with facts := c6.module.raw.facts ++ [targetChange] })
  ]

-- [utest->req~compiler-full-behavioral-correctness~1]
def cases : Except String (List (String × Bool × Temporal.Module)) := do
  let mut result := []
  for inherited in [false, true] do
    for (name, modifier, change, expected) in [
        ("target-swap", "finaltarget", Change.swap, true),
        ("reference-swap", "finalref", Change.swap, false),
        ("final-swap", "final", Change.swap, false),
        ("replace-head-both", "finalref finaltarget", Change.replaceHead, true),
        ("replace-head-reverse", "finaltarget finalref", Change.replaceHead, true),
        ("replace-head-final", "final", Change.replaceHead, false),
        ("target-multiplicity", "finaltarget", Change.addOccurrence, true),
        ("reference-multiplicity", "finalref", Change.addOccurrence, true),
        ("final-multiplicity", "final", Change.addOccurrence, false),
        ("reference-gap", "finalref", Change.gap, true),
        ("target-gap", "finaltarget", Change.gap, false)] do
      result := result ++ [(s!"full-modifier-{name}-{inherited}", expected, ← pinned modifier change inherited)]
  result := result ++ (← staticFinalityCases)
  return result

end ClaferCompiler.Tests.BehavioralFullModifiers
