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

  -- 9. Static final integer reference eliminates both heads and reference letSet
  -- obligations via one quantifier-free staticIntRefFacts invariant (while leaving
  -- hidden scalar values on never-live optional occurrences unconstrained).
  let p9 ← BehavioralFull.parsed "final r -> int 1..1\nfinal q -> int ?\n"
  let m9 := p9.elaborated.model
  let v9 := m9.structural
  let dR9 ← findDecl v9 "r"
  let dOpt9 ← findDecl v9 "q"
  checkStatic "static-intref-all-static" (allStatic v9 m9.modifiers)
  checkStatic "static-intref-chain" (staticChain v9 m9.modifiers dR9)
  checkStatic "static-intref-field-var" (!staticRefField v9 m9.modifiers dR9)
  checkStatic "static-intref-decl" (staticIntRefDecl v9 m9.modifiers dR9)
  checkStatic "static-intref-finalref" (staticFinalRef v9 m9.modifiers dR9)
  checkStatic "static-intref-obligations-empty" ((compiledObligations v9 m9.modifiers).isEmpty)
  checkStatic "static-intref-one-fact" ((staticIntRefFacts v9 m9.modifiers).length == 1)
  let b9 : Bounds := {
    declarations := [((v9.core.structural.get dR9).id, ⟨1, true⟩),
      ((v9.core.structural.get dOpt9).id, ⟨1, true⟩)],
    objects := 3, bitwidth := 3, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let c9 ← (compile ⟨m9, .run []⟩ b9 512).mapError (·.code)
  let intRefStable := Expressions.all [
    .subset (.product (head v9 dR9) (.integer 0)) (.values 0),
    .unary .after (.subset (.product (head v9 dR9) (.integer 0)) (.values 0))]
  let intRefChange := Expressions.all [
    .subset (.product (head v9 dR9) (.integer 0)) (.values 0),
    .unary .after (.subset (.product (head v9 dR9) (.integer 1)) (.values 0))]
  let intRefNeverLiveHidden := Expressions.all [
    .equal (head v9 dOpt9) (.empty .unary),
    .unary .after (.equal (head v9 dOpt9) (.empty .unary)),
    .subset (.product (directPool dOpt9) (.integer 0)) (.values 0),
    .unary .after (.subset (.product (directPool dOpt9) (.integer 1)) (.values 0))]

  -- 9b. Mixed abstract finalref integer target (one static subtype, one dynamic subtype):
  -- static subtype uses staticIntRefFacts; dynamic subtype preserves gap-reset semantics.
  let p9b ← BehavioralFull.parsed "abstract finalref R -> int\nfinal r1 : R 1..1\nr2 : R ?\n"
  let m9b := p9b.elaborated.model
  let v9b := m9b.structural
  let dAbs9b ← findDecl v9b "R"
  let dR19b ← findDecl v9b "r1"
  let dR29b ← findDecl v9b "r2"
  checkStatic "mixed-intref-abs-not-static" (!staticIntRefDecl v9b m9b.modifiers dAbs9b)
  checkStatic "mixed-intref-r1-static" (staticIntRefDecl v9b m9b.modifiers dR19b)
  checkStatic "mixed-intref-r2-dynamic" (!staticIntRefDecl v9b m9b.modifiers dR29b)
  checkStatic "mixed-intref-pool-r1-only" (staticIntRefPool v9b m9b.modifiers == union [directPool dR19b])
  checkStatic "mixed-intref-one-fact" ((staticIntRefFacts v9b m9b.modifiers).length == 1)
  let b9b : Bounds := {
    declarations := [((v9b.core.structural.get dAbs9b).id, ⟨2, false⟩),
      ((v9b.core.structural.get dR19b).id, ⟨1, true⟩),
      ((v9b.core.structural.get dR29b).id, ⟨1, false⟩)],
    objects := 3, bitwidth := 3, minSteps := 3, maxSteps := 3, values := some ⟨0, 1⟩ }
  let c9b ← (compile ⟨m9b, .run []⟩ b9b 512).mapError (·.code)
  let mixedIntRefR1Change := Expressions.all [
    .subset (.product (head v9b dR19b) (.integer 0)) (.values 0),
    .unary .after (.subset (.product (head v9b dR19b) (.integer 1)) (.values 0))]
  let mixedIntRefR2Gap := Expressions.all [
    .mult .some (head v9b dR29b),
    .subset (.product (head v9b dR29b) (.integer 0)) (.values 0),
    .unary .after (.equal (head v9b dR29b) (.empty .unary)),
    .unary .after (.unary .after (Expressions.all [
      .mult .some (head v9b dR29b),
      .subset (.product (head v9b dR29b) (.integer 1)) (.values 0)]))]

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

  -- 12. Pigeonhole-saturated mandatory child: xor phase (scope = 2) under 2 final
  -- vehicles becomes statically immutable while its xor children remain dynamic.
  let p13 ← BehavioralFull.parsed "final Vehicle 2..2\n  xor phase\n    Idle\n    Running\n"
  let m13 := p13.elaborated.model
  let v13 := m13.structural
  let dVeh13 ← findDecl v13 "Vehicle"
  let dPhase13 ← findDecl v13 "phase"
  let dIdle13 ← findDecl v13 "Idle"
  let dRun13 ← findDecl v13 "Running"
  let b13Sat : Bounds := {
    declarations := [((v13.core.structural.get dVeh13).id, ⟨2, false⟩),
      ((v13.core.structural.get dPhase13).id, ⟨2, false⟩),
      ((v13.core.structural.get dIdle13).id, ⟨2, false⟩),
      ((v13.core.structural.get dRun13).id, ⟨2, false⟩)],
    objects := 9, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let caps13Sat := scopeCaps v13 b13Sat
  checkStatic "pigeonhole-xor-minInit-veh" (minInitLive v13 m13.modifiers dVeh13 caps13Sat == 2)
  checkStatic "pigeonhole-xor-minInit-phase" (minInitLive v13 m13.modifiers dPhase13 caps13Sat == 2)
  checkStatic "pigeonhole-xor-phase-unbounded-dynamic" (!staticChain v13 m13.modifiers dPhase13)
  checkStatic "pigeonhole-xor-phase-saturated-static" (staticChain v13 m13.modifiers dPhase13 caps13Sat)
  checkStatic "pigeonhole-xor-idle-dynamic" (!staticChain v13 m13.modifiers dIdle13 caps13Sat)
  checkStatic "pigeonhole-xor-run-dynamic" (!staticChain v13 m13.modifiers dRun13 caps13Sat)
  checkStatic "pigeonhole-xor-mixed" (!allStatic v13 m13.modifiers caps13Sat)
  checkStatic "pigeonhole-xor-static-pool" (staticPool v13 m13.modifiers caps13Sat == union [directPool dVeh13, directPool dPhase13])
  checkStatic "pigeonhole-xor-one-liveness-fact" ((staticLivenessFacts v13 m13.modifiers caps13Sat).length == 1)
  checkStatic "pigeonhole-xor-obligations-empty" ((compiledObligations v13 m13.modifiers caps13Sat).isEmpty)
  let c13Sat ← (compile ⟨m13, .run []⟩ b13Sat 512).mapError (·.code)
  let phaseTransition := Expressions.all [
    .mult .some (head v13 dIdle13),
    .equal (head v13 dRun13) (.empty .unary),
    .unary .after (.mult .some (head v13 dRun13))]
  let phaseMutate := Temporal.Formula.unary .neg (.equal (head v13 dPhase13) (.prime (head v13 dPhase13)))

  -- 13. Negative boundary: same xor phase model with slack scope(phase) = 3 is NOT
  -- saturated and remains dynamic (allowing phase identity replacement).
  let b13Slack : Bounds := {
    declarations := [((v13.core.structural.get dVeh13).id, ⟨2, false⟩),
      ((v13.core.structural.get dPhase13).id, ⟨3, false⟩),
      ((v13.core.structural.get dIdle13).id, ⟨3, false⟩),
      ((v13.core.structural.get dRun13).id, ⟨3, false⟩)],
    objects := 12, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let caps13Slack := scopeCaps v13 b13Slack
  checkStatic "pigeonhole-slack-phase-not-static" (!staticChain v13 m13.modifiers dPhase13 caps13Slack)
  checkStatic "pigeonhole-slack-pool-veh-only" (staticPool v13 m13.modifiers caps13Slack == union [directPool dVeh13])
  let c13Slack ← (compile ⟨m13, .run []⟩ b13Slack 512).mapError (·.code)

  -- 14. Negative boundary: optional xor phase ? (card.low = 0) with scope(phase) = 2
  -- is NOT saturated and remains dynamic (allowing phase disappearance).
  let p14 ← BehavioralFull.parsed "final Vehicle 2..2\n  xor phase ?\n    Idle\n    Running\n"
  let m14 := p14.elaborated.model
  let v14 := m14.structural
  let dVeh14 ← findDecl v14 "Vehicle"
  let dPhase14 ← findDecl v14 "phase"
  let dIdle14 ← findDecl v14 "Idle"
  let dRun14 ← findDecl v14 "Running"
  let b14 : Bounds := {
    declarations := [((v14.core.structural.get dVeh14).id, ⟨2, false⟩),
      ((v14.core.structural.get dPhase14).id, ⟨2, false⟩),
      ((v14.core.structural.get dIdle14).id, ⟨2, false⟩),
      ((v14.core.structural.get dRun14).id, ⟨2, false⟩)],
    objects := 9, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let caps14 := scopeCaps v14 b14
  checkStatic "pigeonhole-optional-phase-not-static" (!staticChain v14 m14.modifiers dPhase14 caps14)
  let c14 ← (compile ⟨m14, .run []⟩ b14 512).mapError (·.code)
  let optPhaseDrop := Expressions.all [
    .mult .some (head v14 dPhase14),
    .unary .after (.equal (head v14 dPhase14) (.empty .unary))]

  -- 15. Abstract parent subtype summing (Car + Truck -> Vehicle) and multiplicity l > 1
  -- with pigeonhole-induced static finalref integer reference.
  let p15a ← BehavioralFull.parsed "abstract Vehicle\n  phase 1..1\nfinal Car : Vehicle 1..1\nfinal Truck : Vehicle 1..1\n"
  let m15a := p15a.elaborated.model
  let v15a := m15a.structural
  let dVeh15a ← findDecl v15a "Vehicle"
  let dPhase15a ← findDecl v15a "phase"
  let dCar15a ← findDecl v15a "Car"
  let dTruck15a ← findDecl v15a "Truck"
  let b15a : Bounds := {
    declarations := [((v15a.core.structural.get dVeh15a).id, ⟨2, false⟩),
      ((v15a.core.structural.get dPhase15a).id, ⟨2, false⟩),
      ((v15a.core.structural.get dCar15a).id, ⟨1, false⟩),
      ((v15a.core.structural.get dTruck15a).id, ⟨1, false⟩)],
    objects := 5, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let caps15a := scopeCaps v15a b15a
  checkStatic "pigeonhole-abs-parent-minInit" (minInitLive v15a m15a.modifiers dVeh15a caps15a == 2)
  checkStatic "pigeonhole-abs-parent-static" (staticChain v15a m15a.modifiers dVeh15a caps15a)
  checkStatic "pigeonhole-abs-child-saturated" (staticChain v15a m15a.modifiers dPhase15a caps15a)
  checkStatic "pigeonhole-abs-all-static" (allStatic v15a m15a.modifiers caps15a)
  checkStatic "pigeonhole-abs-live-nonvar" ((schemaFor v15a m15a.modifiers caps15a).mutableFields[1]? == some false)

  let p15b ← BehavioralFull.parsed "final Car 2..2\n  finalref wheel ->> int 2..2\n"
  let m15b := p15b.elaborated.model
  let v15b := m15b.structural
  let dCar15b ← findDecl v15b "Car"
  let dWheel15b ← findDecl v15b "wheel"
  let b15bSat : Bounds := {
    declarations := [((v15b.core.structural.get dCar15b).id, ⟨2, false⟩),
      ((v15b.core.structural.get dWheel15b).id, ⟨4, false⟩)],
    objects := 7, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let b15bSlack : Bounds := { b15bSat with
    declarations := [((v15b.core.structural.get dCar15b).id, ⟨2, false⟩),
      ((v15b.core.structural.get dWheel15b).id, ⟨5, false⟩)],
    objects := 8 }
  let caps15bSat := scopeCaps v15b b15bSat
  let caps15bSlack := scopeCaps v15b b15bSlack
  checkStatic "pigeonhole-mult2-wheel-saturated" (staticChain v15b m15b.modifiers dWheel15b caps15bSat)
  checkStatic "pigeonhole-mult2-wheel-all-static" (allStatic v15b m15b.modifiers caps15bSat)
  checkStatic "pigeonhole-mult2-wheel-intref-static" (staticIntRefDecl v15b m15b.modifiers dWheel15b caps15bSat)
  checkStatic "pigeonhole-mult2-wheel-obligations-empty" ((compiledObligations v15b m15b.modifiers caps15bSat).isEmpty)
  checkStatic "pigeonhole-mult2-wheel-one-intref-fact" ((staticIntRefFacts v15b m15b.modifiers caps15bSat).length == 1)
  checkStatic "pigeonhole-mult2-wheel-slack-not-static" (!staticChain v15b m15b.modifiers dWheel15b caps15bSlack)
  let c15bSat ← (compile ⟨m15b, .run []⟩ b15bSat 512).mapError (·.code)
  let wheelIntRefStable := Expressions.all [
    .subset (.product (head v15b dWheel15b) (.integer 0)) (.values 0),
    .unary .after (.subset (.product (head v15b dWheel15b) (.integer 0)) (.values 0))]
  let wheelIntRefChange := Expressions.all [
    .subset (.product (head v15b dWheel15b) (.integer 0)) (.values 0),
    .unary .after (.subset (.product (head v15b dWheel15b) (.integer 1)) (.values 0))]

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
    ("full-static-intref-stable", true, { c9.module.raw with facts := c9.module.raw.facts ++ [intRefStable] }),
    ("full-static-intref-change", false, { c9.module.raw with facts := c9.module.raw.facts ++ [intRefChange] }),
    ("full-static-intref-never-live-hidden", true, { c9.module.raw with facts := c9.module.raw.facts ++ [intRefNeverLiveHidden] }),
    ("full-static-intref-mixed-static-change", false, { c9b.module.raw with facts := c9b.module.raw.facts ++ [mixedIntRefR1Change] }),
    ("full-static-intref-mixed-gap", true, { c9b.module.raw with facts := c9b.module.raw.facts ++ [mixedIntRefR2Gap] }),
    ("full-static-final-mixed-absref-gap", true, { c10.module.raw with facts := c10.module.raw.facts ++ [r2GapRefChange] }),
    ("full-static-final-mixed-absref-static-change", false, { c10.module.raw with facts := c10.module.raw.facts ++ [r1RefChange] }),
    ("full-pigeonhole-xor-phase-transition", true, { c13Sat.module.raw with facts := c13Sat.module.raw.facts ++ [phaseTransition] }),
    ("full-pigeonhole-xor-phase-mutate", false, { c13Sat.module.raw with facts := c13Sat.module.raw.facts ++ [phaseMutate] }),
    ("full-pigeonhole-xor-phase-slack-replace", true, { c13Slack.module.raw with facts := c13Slack.module.raw.facts ++ [phaseMutate] }),
    ("full-pigeonhole-optional-phase-drop", true, { c14.module.raw with facts := c14.module.raw.facts ++ [optPhaseDrop] }),
    ("full-pigeonhole-wheel-intref-stable", true, { c15bSat.module.raw with facts := c15bSat.module.raw.facts ++ [wheelIntRefStable] }),
    ("full-pigeonhole-wheel-intref-change", false, { c15bSat.module.raw with facts := c15bSat.module.raw.facts ++ [wheelIntRefChange] })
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
