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

  -- 7. Unused abstract with dynamic sibling and zero final modifiers emits no static liveness fact.
  let p7 ← BehavioralFull.parsed "abstract Unused\nD ?\n"
  let m7 := p7.elaborated.model
  let v7 := m7.structural
  checkStatic "unused-abstract-not-all-static" (!allStatic v7 m7.modifiers)
  checkStatic "unused-abstract-no-liveness-fact" ((staticLivenessFacts v7 m7.modifiers).isEmpty)

  -- 8. Mixed abstract hierarchy emits a flat concrete staticPool without root/abstract duplication.
  let p8 ← BehavioralFull.parsed "abstract Base\nabstract Sub : Base\nfinal a1 : Sub ?\nfinal a2 : Sub ?\nD ?\n"
  let m8 := p8.elaborated.model
  let v8 := m8.structural
  let dA18 ← findDecl v8 "a1"
  let dA28 ← findDecl v8 "a2"
  let dD8 ← findDecl v8 "D"
  checkStatic "mixed-hier-flat-pool" (staticPool v8 m8.modifiers == union [directPool dA18, directPool dA28])
  checkStatic "mixed-hier-one-liveness-fact" ((staticLivenessFacts v8 m8.modifiers).length == 1)
  checkStatic "mixed-hier-obligations-empty" ((compiledObligations v8 m8.modifiers).isEmpty)
  let b8 : Bounds := {
    declarations := [((v8.core.structural.get dA18).id, ⟨1, false⟩),
      ((v8.core.structural.get dA28).id, ⟨1, false⟩),
      ((v8.core.structural.get dD8).id, ⟨1, false⟩)],
    objects := 4, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let c8 ← (compile ⟨m8, .run []⟩ b8 512).mapError (·.code)
  let hierOk := Expressions.all [.mult .some (head v8 dA18), .mult .some (head v8 dD8),
    .unary .after (.equal (head v8 dD8) (.empty .unary))]
  let hierBad := Expressions.all [.mult .some (head v8 dA18),
    .unary .after (.equal (head v8 dA18) (.empty .unary))]

  -- 9. Static final integer reference drops heads obligation but keeps scalar reference stability.
  let p9 ← BehavioralFull.parsed "final r -> int 1..1\n"
  let m9 := p9.elaborated.model
  let v9 := m9.structural
  let dR9 ← findDecl v9 "r"
  checkStatic "static-intref-all-static" (allStatic v9 m9.modifiers)
  checkStatic "static-intref-chain" (staticChain v9 m9.modifiers dR9)
  checkStatic "static-intref-field-var" (!staticRefField v9 m9.modifiers dR9)
  checkStatic "static-intref-keeps-ref-only" ((compiledObligations v9 m9.modifiers).length == 1)

  -- 10. Mixed abstract finalref (one static, one dynamic subtype) keeps rawDeref mutable.
  let p10 ← BehavioralFull.parsed "final T 2..2\nabstract finalref R -> T\nfinal r1 : R 1..1\nr2 : R ?\n"
  let m10 := p10.elaborated.model
  let v10 := m10.structural
  let dT10 ← findDecl v10 "T"
  let dAbs10 ← findDecl v10 "R"
  let dR110 ← findDecl v10 "r1"
  let dR210 ← findDecl v10 "r2"
  checkStatic "mixed-absref-owner-not-static" (!staticChain v10 m10.modifiers dAbs10)
  checkStatic "mixed-absref-field-var" (!staticRefField v10 m10.modifiers dAbs10)
  checkStatic "mixed-absref-r1-static-head" (staticChain v10 m10.modifiers dR110)
  let b10 : Bounds := {
    declarations := [((v10.core.structural.get dT10).id, ⟨2, true⟩),
      ((v10.core.structural.get dAbs10).id, ⟨2, false⟩),
      ((v10.core.structural.get dR110).id, ⟨1, true⟩),
      ((v10.core.structural.get dR210).id, ⟨1, false⟩)],
    objects := 5, bitwidth := 4, minSteps := 3, maxSteps := 3, values := some ⟨0, 1⟩ }
  let c10 ← (compile ⟨m10, .run []⟩ b10 512).mapError (·.code)
  let r2GapRefChange := Temporal.Formula.exists_ (directPool dT10)
    (.exists_ (.diff (directPool dT10) (.var 0))
      (Expressions.all [
        .mult .some (head v10 dR210),
        .subset (.product (head v10 dR210) (.var 1)) (rawDeref dAbs10),
        .unary .after (.equal (head v10 dR210) (.empty .unary)),
        .unary .after (.unary .after (Expressions.all [
          .mult .some (head v10 dR210),
          .subset (.product (head v10 dR210) (.var 0)) (rawDeref dAbs10)]))]))
  let r1RefChange := Temporal.Formula.exists_ (directPool dT10)
    (.exists_ (.diff (directPool dT10) (.var 0))
      (.binary .conj (.subset (.product (head v10 dR110) (.var 1)) (rawDeref dAbs10))
        (.unary .after (.subset (.product (head v10 dR110) (.var 0)) (rawDeref dAbs10)))))

  -- 11. Deep nested final chains (static and under dynamic parent) converge cleanly in polynomial time.
  let deepDynSrc := "D ?\n" ++
    String.join ((List.range 12).map fun i => String.ofList (List.replicate (2 * (i + 1)) ' ') ++ s!"final c{i} ?\n") ++
    String.join ((List.range 10).map fun i => s!"S{i} ?\n")
  let p11 ← BehavioralFull.parsed deepDynSrc
  let m11 := p11.elaborated.model
  let v11 := m11.structural
  let dC11 ← findDecl v11 "c11"
  checkStatic "deep-dyn-final-not-static" (!staticChain v11 m11.modifiers dC11)
  checkStatic "deep-dyn-no-liveness-fact" ((staticLivenessFacts v11 m11.modifiers).isEmpty)
  let deepStaticSrc :=
    String.join ((List.range 24).map fun i => String.ofList (List.replicate (2 * i) ' ') ++ s!"final A{i} ?\n")
  let p12 ← BehavioralFull.parsed deepStaticSrc
  let m12 := p12.elaborated.model
  let v12 := m12.structural
  let dA23 ← findDecl v12 "A23"
  checkStatic "deep-static-final-chain" (staticChain v12 m12.modifiers dA23)
  checkStatic "deep-static-all-static" (allStatic v12 m12.modifiers)
  checkStatic "deep-static-obligations-empty" ((compiledObligations v12 m12.modifiers).isEmpty)

  return [
    ("full-static-final-chain-stable", true, { c1.module.raw with facts := c1.module.raw.facts ++ [b1Stable] }),
    ("full-static-final-chain-toggle", false, { c1.module.raw with facts := c1.module.raw.facts ++ [b1Toggle] }),
    ("full-static-final-mixed-dynamic", true, { c2.module.raw with facts := c2.module.raw.facts ++ [mixedOk] }),
    ("full-static-final-mixed-mutate", false, { c2.module.raw with facts := c2.module.raw.facts ++ [mixedBad] }),
    ("full-static-final-objref-change", false, { c3.module.raw with facts := c3.module.raw.facts ++ [refChange] }),
    ("full-static-final-inhref-change", false, { c4.module.raw with facts := c4.module.raw.facts ++ [inhRefChange] }),
    ("full-static-final-dynamic-gap", true, { c5.module.raw with facts := c5.module.raw.facts ++ [gapReset] }),
    ("full-static-final-dynamic-drop", false, { c5.module.raw with facts := c5.module.raw.facts ++ [liveDrop] }),
    ("full-static-final-target-change", false, { c6.module.raw with facts := c6.module.raw.facts ++ [targetChange] }),
    ("full-static-final-hier-dynamic", true, { c8.module.raw with facts := c8.module.raw.facts ++ [hierOk] }),
    ("full-static-final-hier-mutate", false, { c8.module.raw with facts := c8.module.raw.facts ++ [hierBad] }),
    ("full-static-final-mixed-absref-gap", true, { c10.module.raw with facts := c10.module.raw.facts ++ [r2GapRefChange] }),
    ("full-static-final-mixed-absref-static-change", false, { c10.module.raw with facts := c10.module.raw.facts ++ [r1RefChange] })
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
