module

public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsFormulaQuantifiers
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsContexts
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsRangeBridge
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsBuilt

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full
open Backend.Alloy.Temporal
open IR.Behavioral
open Backend.Alloy.Behavioral.Full.Expressions

namespace FormulaObservation

theorem letSet {A D : Nat → Type} {C U : Type}
    {σ : Clafer.Behavioral.Trace C U} {O : Clafer.Behavioral.PartialObservation A D U}
    {ρ : Clafer.Behavioral.Environment U n} {d : D n} {S : Set U}
    {a : Clafer.Behavioral.Formula A D (n + 1)} {lets : LetEnv}
    (source : O.domain d ρ t = some S)
    (body : FormulaObservation s w τ e t σ O (ρ.push S) a target lets) :
    FormulaObservation s w τ e t σ O ρ (.letSet d a) target lets := by
  have canon : O.canonical.domain d ρ t = S := by
    simp [Clafer.Behavioral.PartialObservation.canonical, Clafer.Behavioral.PartialObservation.complete, source]
  have original : (Clafer.Behavioral.Formula.letSet d a).Defined σ O ρ t ↔ a.Defined σ O (ρ.push S) t := by
    simp [Clafer.Behavioral.Formula.Defined, source]
  refine ⟨body.built, body.defined.trans original.symm, ?_, ?_, ?_⟩
  · intro hd; simpa only [Clafer.Behavioral.Formula.raw, canon] using body.raw (original.mp hd)
  · intro hd; simpa only [Clafer.Behavioral.Formula.denote, canon] using body.positive (original.mp hd)
  · intro hd; simpa only [Clafer.Behavioral.Formula.denote, canon] using body.negative (original.mp hd)

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem letBind {A D : Nat → Type} {C U : Type}
    {σ : Clafer.Behavioral.Trace C U} {O : Clafer.Behavioral.PartialObservation A D U}
    {ρ : Clafer.Behavioral.Environment U n} {d : D n} {S : Set U}
    {a : Clafer.Behavioral.Formula A D (n + 1)} {value : Rel}
    {target : Backend.Alloy.Behavioral.Partial.Translation} {lets : LetEnv}
    (source : O.domain d ρ t = some S)
    (body : FormulaObservation s w τ e t σ O (ρ.push S) a target
      ((fun u => value.eval s w τ e u lets) :: lets)) :
    FormulaObservation s w τ e t σ O ρ (.letSet d a)
      (Backend.Alloy.Behavioral.Partial.letBind value target) lets := by
  have hlet := FormulaObservation.letSet source body
  refine ⟨Partial.letBind_built value body.built, ?_, ?_, ?_, ?_⟩
  · change (if Backend.Alloy.Behavioral.Partial.knownTrue target.defined then
        Backend.Alloy.Temporal.Formula.truth
      else Backend.Alloy.Temporal.Formula.let_ value target.defined).Holds s w τ e t lets ↔ _
    split
    · rename_i hkt
      exact ⟨fun _ => hlet.defined.mp (Partial.knownTrue_sound body.built.defined hkt e _ t),
        fun _ => True.intro⟩
    · exact (Encoding.holds_let body.built.defined).trans hlet.defined
  · intro hd; exact (Encoding.holds_let body.built.truth.raw).trans (hlet.raw hd)
  · intro hd; exact (Encoding.holds_let body.built.truth.positive).trans (hlet.positive hd)
  · intro hd; exact (Encoding.holds_let body.built.truth.negative).trans (hlet.negative hd)

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem singletonCapture {A D : Nat → Type} {C U : Type}
    {σ : Clafer.Behavioral.Trace C U} {O : Clafer.Behavioral.PartialObservation A D U}
    {ρ : Clafer.Behavioral.Environment U n} {d : D n} {x : U} {f : U → Atom}
    {a : Clafer.Behavioral.Formula A D (n + 1)} {domain : Rel}
    {target : Backend.Alloy.Behavioral.Partial.Translation} {lets : LetEnv}
    (rows : Mixed.Unary f {x} (domain.eval s w τ e t lets))
    (source : O.domain d ρ t = some {x})
    (body : FormulaObservation s w τ (f x :: e) t σ O (ρ.push {x}) a target lets) :
    FormulaObservation s w τ e t σ O ρ (.letSet d a)
      (Backend.Alloy.Behavioral.Partial.singletonCapture domain target) lets := by
  have hlet := FormulaObservation.letSet source body
  have hex (p : Formula) (hp : p.Built) :
      (Formula.exists_ domain p).Holds s w τ e t lets ↔ p.Holds s w τ (f x :: e) t lets := by
    rw [Mixed.exists_unary hp rows]
    simp only [Set.mem_singleton_iff, exists_eq_left]
  refine ⟨Partial.singletonCapture_built domain body.built, ?_, ?_, ?_, ?_⟩
  · change (if Backend.Alloy.Behavioral.Partial.knownTrue target.defined then
        Backend.Alloy.Temporal.Formula.truth
      else Backend.Alloy.Temporal.Formula.exists_ domain target.defined).Holds s w τ e t lets ↔ _
    split
    · rename_i hkt
      exact ⟨fun _ => hlet.defined.mp (Partial.knownTrue_sound body.built.defined hkt (f x :: e) lets t),
        fun _ => True.intro⟩
    · exact (hex _ body.built.defined).trans hlet.defined
  · intro hd; exact (hex _ body.built.truth.raw).trans (hlet.raw hd)
  · intro hd; exact (hex _ body.built.truth.positive).trans (hlet.positive hd)
  · intro hd; exact (hex _ body.built.truth.negative).trans (hlet.negative hd)

end FormulaObservation

namespace Expressions
variable {v : IR.BehavioralStructural.Validated k} {b : Expression.Ranges.Inputs k}
  {s : Schema} {τ : Trace} {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)}
  {labels : Fin o ↪ Nat} {c : Context n} {ρ : Clafer.Behavioral.Environment (Completion o) n}
  {e : Environment} {t fuel : Nat} {lets : LetEnv} {active : Fin n → Bool} {next : Pass k}

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem formula_quantStep (model : ModelRows v b s τ σ labels)
    (ih : PassObservation v b s τ σ labels next) (built : SyntaxBuilt.PassBuilt next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (domainBound : Expression.Ranges.CollectionBound b c.estimates d estimate)
    (bodyBound : Expression.Ranges.FormulaBound b (Expression.Ranges.push c.estimates (Expression.Ranges.singleton estimate)) a)
    (vars : LetAnalysis.VarsOkFormula active (fun i => c.varRigid[i]) (.quant q d a))
    (success : (lowerStep v b fuel next).formula c (.quant q d a) = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (SemanticsBridge.Behavioral.Expression.formula (Sets.model v) σ completeIntegers (.quant q d a)) result lets := by
  have varsDomain : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) d :=
    vars.step fun _ _ h => by
      simp only [LetAnalysis.varUsedFormula, Bool.or_eq_false_iff] at h
      exact h.1
  have varsBody : LetAnalysis.VarsOkFormula (Fin.cases true active)
      (Fin.cases true (fun i => c.varRigid[i])) a :=
    vars.push_rigid fun _ _ h => by
      simp only [LetAnalysis.varUsedFormula, Bool.or_eq_false_iff] at h
      exact h.2
  let elemHead := Backend.Alloy.Behavioral.Full.LetAnalysis.collectionHeadDecl v c.varElem c.liveOwner d
  let elemSingle := some elemHead
  change (do
    let estimate ← collectionEstimate b fuel c d
    let domain ← next.collection c d
    partialMapM domain fun relation => do
      let one ← next.formula ((c.shift 1).push (.var 0) (Expression.Ranges.singleton estimate) true elemSingle elemHead) a
      let two ← next.formula ((c.shift 2).push (.var 0) (Expression.Ranges.singleton estimate) true elemSingle elemHead) a
      pure (Backend.Alloy.Behavioral.Partial.quantify q relation .truth one two)) = .ok result at success
  cases he : collectionEstimate b fuel c d with
  | error error => rw [he] at success; contradiction
  | ok r =>
    have same := Expression.Ranges.collection_unique (collectionEstimate_certificate he) domainBound
    subst r
    cases hd : next.collection c d with
    | error error => rw [he, hd] at success; contradiction
    | ok domain =>
      rw [he, hd] at success
      have observed := ih.collection hc d domain estimate domainBound varsDomain hd
      let compileBody := fun relation => do
        let one ← next.formula ((c.shift 1).push (.var 0) (Expression.Ranges.singleton estimate) true elemSingle elemHead) a
        let two ← next.formula ((c.shift 2).push (.var 0) (Expression.Ranges.singleton estimate) true elemSingle elemHead) a
        pure (Backend.Alloy.Behavioral.Partial.quantify q relation .truth one two)
      change partialMapM domain compileBody = .ok result at success
      refine partialMapM_observation domain compileBody result observed.built ?_ success ?_ ?_
      · intro _ relation body _ hb
        exact (SyntaxBuilt.bind (built.formula _ a) (fun one ho =>
          SyntaxBuilt.bind (built.formula _ a) (fun two ht =>
            SyntaxBuilt.pure (SyntaxBuilt.quantify q relation one two ho ht)))) body hb
      · intro defined
        obtain ⟨S, hs, _⟩ := defined
        exact observed.complete S hs
      · intro relation body hrel hbody
        obtain ⟨S, hS, term, rows⟩ := observed.sound relation hrel
        have semantic := Ranges.collection_bound model.ranges hc.ranges domainBound hS
        have inside := collection_inside model hc domainBound hS
        cases ho : next.formula ((c.shift 1).push (.var 0) (Expression.Ranges.singleton estimate) true elemSingle elemHead) a with
        | error error => unfold compileBody at hbody; rw [ho] at hbody; contradiction
        | ok one =>
          cases ht : next.formula ((c.shift 2).push (.var 0) (Expression.Ranges.singleton estimate) true elemSingle elemHead) a with
          | error error => unfold compileBody at hbody; rw [ho, ht] at hbody; contradiction
          | ok two =>
            unfold compileBody at hbody
            rw [ho, ht] at hbody
            have same := Except.ok.inj hbody
            subst body
            have hvarsOne : LetAnalysis.VarsOkFormula (Fin.cases true active)
                (fun i => (((c.shift 1).push (.var 0) (Expression.Ranges.singleton estimate) true elemSingle elemHead).varRigid[i])) a := by
              simpa only [Context.push, Context.shift, LexicalRows.pushBool_fun] using varsBody
            have hvarsTwo : LetAnalysis.VarsOkFormula (Fin.cases true active)
                (fun i => (((c.shift 2).push (.var 0) (Expression.Ranges.singleton estimate) true elemSingle elemHead).varRigid[i])) a := by
              simpa only [Context.push, Context.shift, LexicalRows.pushBool_fun] using varsBody
            apply FormulaObservation.quantify q (completionAtom labels).injective term rows hS
              (built.formula _ a one ho) (built.formula _ a two ht)
            · intro x hx
              have hhead : ∀ d' : Fin k, elemHead = some d'.val → x ∈ (σ.raw (Sets.model v) t).head d' :=
                fun d' hd' => LetAnalysis.collectionHeadDecl_sound model.structural hc.varElem_ok hc.liveOwner_ok d hS d' hd' hx
              have context := (hc.shift [completionAtom labels x]).pushWith (.var 0)
                (Expression.Ranges.singleton estimate) {x} (.var 0)
                (fun _ => Mixed.unary_singleton x) (Set.singleton_subset_iff.mpr (inside hx))
                (semantic.singleton_member hx) elemSingle (LetAnalysis.singletonSpec_of_headDecl hhead)
                elemHead (fun d' hd' y hy => (Set.mem_singleton_iff.mp hy) ▸ hhead d' hd')
              exact ih.formula context a one bodyBound hvarsOne ho
            · intro x hx y hy
              have hhead : ∀ d' : Fin k, elemHead = some d'.val → y ∈ (σ.raw (Sets.model v) t).head d' :=
                fun d' hd' => LetAnalysis.collectionHeadDecl_sound model.structural hc.varElem_ok hc.liveOwner_ok d hS d' hd' hy
              have context := (hc.shift [completionAtom labels y, completionAtom labels x]).pushWith (.var 0)
                (Expression.Ranges.singleton estimate) {y} (.var 0)
                (fun _ => Mixed.unary_singleton y) (Set.singleton_subset_iff.mpr (inside hy))
                (semantic.singleton_member hy) elemSingle (LetAnalysis.singletonSpec_of_headDecl hhead)
                elemHead (fun d' hd' z hz => (Set.mem_singleton_iff.mp hz) ▸ hhead d' hd')
              exact ih.formula context a two bodyBound hvarsTwo ht

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem formula_letStep (model : ModelRows v b s τ σ labels)
    (ih : PassObservation v b s τ σ labels next) (built : SyntaxBuilt.PassBuilt next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (domainBound : Expression.Ranges.CollectionBound b c.estimates d estimate)
    (bodyBound : Expression.Ranges.FormulaBound b (Expression.Ranges.push c.estimates estimate) a)
    (vars : LetAnalysis.VarsOkFormula active (fun i => c.varRigid[i]) (.letSet d a))
    (success : (lowerStep v b fuel next).formula c (.letSet d a) = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (SemanticsBridge.Behavioral.Expression.formula (Sets.model v) σ completeIntegers (.letSet d a)) result lets := by
  have varsDomain : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) d :=
    vars.step fun _ _ h => by
      simp only [LetAnalysis.varUsedFormula, Bool.or_eq_false_iff] at h
      exact h.1
  have varsBodyRigid : LetAnalysis.VarsOkFormula (Fin.cases true active)
      (Fin.cases true (fun i => c.varRigid[i])) a :=
    vars.push_rigid fun _ _ h => by
      simp only [LetAnalysis.varUsedFormula, Bool.or_eq_false_iff] at h
      exact h.2
  cases he : collectionEstimate b fuel c d with
  | error error => simp [lowerStep, he, bind, Except.bind] at success
  | ok r =>
    have same := Expression.Ranges.collection_unique (collectionEstimate_certificate he) domainBound
    subst r
    cases hd : next.collection c d with
    | error error => simp [lowerStep, he, hd, bind, Except.bind] at success
    | ok domain =>
      have observed := ih.collection hc d domain estimate domainBound varsDomain hd
      let elemHead := Backend.Alloy.Behavioral.Full.LetAnalysis.collectionHeadDecl v c.varElem c.liveOwner d
      let singleRaw := Backend.Alloy.Behavioral.Full.LetAnalysis.singletonRaw v fuel
        c.estimates c.varSingle c.liveOwner d estimate
      let compileBody : Rel → Result Translation := fun relation =>
        if Backend.Alloy.Behavioral.Full.LetAnalysis.isRigid k c.letRigid relation then do
          let body ← next.formula (c.enterLet estimate true singleRaw elemHead) a
          pure (Backend.Alloy.Behavioral.Partial.letBind relation body)
        else if !(Backend.Alloy.Behavioral.Full.LetAnalysis.varUsedAt k fuel).formula false 0 a then do
          let body ← next.formula (c.enterLet estimate false singleRaw elemHead) a
          pure (Backend.Alloy.Behavioral.Partial.letBind relation body)
        else if singleRaw.isSome then do
          let body ← next.formula ((c.shift 1).push (.var 0) estimate true singleRaw elemHead) a
          pure (Backend.Alloy.Behavioral.Partial.singletonCapture relation body)
        else
          partialMapM (Backend.Alloy.Behavioral.Full.Value.capture (c.captureAliases estimate.values) relation estimate.budget)
            fun frozen => next.formula (c.push frozen estimate true none elemHead) a
      have hrun : partialMapM domain compileBody = .ok result := by
        simpa only [lowerStep, he, hd, bind, Except.bind, elemHead, singleRaw, compileBody] using success
      refine partialMapM_observation domain compileBody result observed.built ?_ hrun ?_ ?_
      · intro _ relation body _ hb
        unfold compileBody at hb
        split at hb
        · exact (SyntaxBuilt.bind (built.formula _ a) (fun b' hb' =>
            SyntaxBuilt.pure (Partial.letBind_built relation hb'))) body hb
        · split at hb
          · exact (SyntaxBuilt.bind (built.formula _ a) (fun b' hb' =>
              SyntaxBuilt.pure (Partial.letBind_built relation hb'))) body hb
          · split at hb
            · exact (SyntaxBuilt.bind (built.formula _ a) (fun b' hb' =>
                SyntaxBuilt.pure (Partial.singletonCapture_built relation hb'))) body hb
            · exact SyntaxBuilt.partialMapM _ _ (Value.capture_built _ _ _)
                (fun frozen => built.formula (c.push frozen estimate true none elemHead) a) body hb
      · intro defined
        obtain ⟨S, hs, _⟩ := defined
        exact observed.complete S hs
      · intro relation body hrel hbody
        obtain ⟨S, hS, term, rows⟩ := observed.sound relation hrel
        have semantic := Ranges.collection_bound model.ranges hc.ranges domainBound hS
        have inside := collection_inside model hc domainBound hS
        have helemHead : ∀ d' : Fin k, elemHead = some d'.val → ∀ x ∈ S, x ∈ (σ.raw (Sets.model v) t).head d' :=
          fun d' hd' _ hx => LetAnalysis.collectionHeadDecl_sound model.structural hc.varElem_ok hc.liveOwner_ok d hS d' hd' hx
        have hsingleRaw : ∀ od,
            Backend.Alloy.Behavioral.Full.LetAnalysis.singletonDeclOf k singleRaw = some od →
              LetAnalysis.SingletonSpec v σ t S od := by
          intro od hod
          dsimp only [singleRaw, Backend.Alloy.Behavioral.Full.LetAnalysis.singletonRaw] at hod
          cases hs : (Backend.Alloy.Behavioral.Full.LetAnalysis.singletonAt v fuel).collection
              c.estimates c.varSingle c.liveOwner d with
          | some od' =>
            simp only [hs, LetAnalysis.singletonDeclOf_toRaw, Option.some.injEq] at hod
            subst hod
            exact (LetAnalysis.singletonAt_sound model.structural fuel).2
              d hc.ranges.lookup hc.varSingle_ok hc.liveOwner_ok hS hs
          | none =>
            simp only [hs] at hod
            split at hod
            · rename_i hcard
              simp only [Backend.Alloy.Behavioral.Full.LetAnalysis.singletonDeclOf,
                Option.some.injEq] at hod
              subst od
              simp only [Bool.and_eq_true, beq_iff_eq] at hcard
              have hncard : S.ncard = 1 := by
                have := semantic.lower
                have := semantic.card
                omega
              obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hncard
              exact ⟨x, hx, fun _ h' => by cases h'⟩
            · simp [Backend.Alloy.Behavioral.Full.LetAnalysis.singletonDeclOf] at hod
        unfold compileBody at hbody
        split at hbody
        · rename_i hrigid
          cases hbf : next.formula (c.enterLet estimate true singleRaw elemHead) a with
          | error err => simp [hbf, bind, Except.bind] at hbody
          | ok bodyRes =>
            have beq : Backend.Alloy.Behavioral.Partial.letBind relation bodyRes = body := by
              simpa [hbf, bind, Except.bind, pure, Except.pure] using hbody
            subst body
            have hstable := LetAnalysis.isRigid_sound (s := s) (w := b.width) (e := e)
              model.staticSigs model.staticParent hc.context.letRigid_ok term hrigid
            have context := hc.enterLet relation estimate true S rows (fun _ => hstable)
              inside semantic singleRaw hsingleRaw elemHead helemHead
            have hvars : LetAnalysis.VarsOkFormula (Fin.cases true active)
                (fun i => (c.enterLet estimate true singleRaw elemHead).varRigid[i]) a := by
              simpa only [Context.enterLet, LexicalRows.pushBool_fun] using varsBodyRigid
            exact FormulaObservation.letBind hS (ih.formula context a bodyRes bodyBound hvars hbf)
        · split at hbody
          · rename_i hnotTemp
            cases hbf : next.formula (c.enterLet estimate false singleRaw elemHead) a with
            | error err => simp [hbf, bind, Except.bind] at hbody
            | ok bodyRes =>
              have beq : Backend.Alloy.Behavioral.Partial.letBind relation bodyRes = body := by
                simpa [hbf, bind, Except.bind, pure, Except.pure] using hbody
              subst body
              have hnot : LetAnalysis.varUsedFormula false 0 a = false :=
                (LetAnalysis.varUsedAt_sound k fuel).2.2.2.2.2.2 false 0 a (by simpa using hnotTemp)
              have context := hc.enterLet relation estimate false S rows (fun h => by cases h)
                inside semantic singleRaw hsingleRaw elemHead helemHead
              have hvars : LetAnalysis.VarsOkFormula (Fin.cases true active)
                  (fun i => (c.enterLet estimate false singleRaw elemHead).varRigid[i]) a := by
                simpa only [Context.enterLet, LexicalRows.pushBool_fun] using
                  (vars.push_nonRigid hnot fun _ _ h => by
                    simp only [LetAnalysis.varUsedFormula,
                      Bool.or_eq_false_iff] at h
                    exact h.2)
              exact FormulaObservation.letBind hS (ih.formula context a bodyRes bodyBound hvars hbf)
          · split at hbody
            · rename_i hsingle
              cases hbf : next.formula ((c.shift 1).push (.var 0) estimate true singleRaw elemHead) a with
              | error err => simp [hbf, bind, Except.bind] at hbody
              | ok bodyRes =>
                have beq : Backend.Alloy.Behavioral.Partial.singletonCapture relation bodyRes = body := by
                  simpa [hbf, bind, Except.bind, pure, Except.pure] using hbody
                subst body
                have hsome : ∃ od, Backend.Alloy.Behavioral.Full.LetAnalysis.singletonDeclOf k singleRaw = some od := by
                  obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hsingle
                  cases raw with
                  | none => exact ⟨none, by simp [hraw, Backend.Alloy.Behavioral.Full.LetAnalysis.singletonDeclOf]⟩
                  | some id => exact ⟨if h : id < k then some ⟨id, h⟩ else none,
                      by simp [hraw, Backend.Alloy.Behavioral.Full.LetAnalysis.singletonDeclOf]⟩
                obtain ⟨od, hod⟩ := hsome
                obtain ⟨x, hSx, _⟩ := hsingleRaw od hod
                subst S
                have context := (hc.shift [completionAtom labels x]).pushWith (.var 0) estimate {x}
                  (.var 0) (fun _ => Mixed.unary_singleton x) inside semantic singleRaw hsingleRaw
                  elemHead helemHead
                have hvars : LetAnalysis.VarsOkFormula (Fin.cases true active)
                    (fun i => ((c.shift 1).push (.var 0) estimate true singleRaw elemHead).varRigid[i]) a := by
                  simpa only [Context.push, Context.shift, LexicalRows.pushBool_fun] using varsBodyRigid
                exact FormulaObservation.singletonCapture rows hS
                  (ih.formula context a bodyRes bodyBound hvars hbf)
            · have aliases : ∀ entry ∈ c.captureAliases estimate.values, Stable s b.width τ e entry lets :=
                fun entry he => hc.aliases entry (List.mem_filter.mp he).1
              refine partialMapM_observation _ _ body (Value.capture_built _ _ _)
                (fun _ frozen result _ hr => built.formula (c.push frozen estimate true none elemHead) a result hr) hbody ?_ ?_
              · intro _
                obtain ⟨frozen, hcap, _⟩ := source_capture_complete (completionAtom labels).injective rows
                  (fun entry he => (aliases entry he).term)
                  (fun x hx => by
                    obtain ⟨entry, he, hrows⟩ := captureAliases_cover hc inside semantic x hx
                    exact ⟨entry, he, hrows t⟩) semantic.card
                exact ⟨frozen, hcap⟩
              · intro frozen result hcap hr
                have stable := capture_stable aliases hcap
                have frozenRows := source_capture_frozen rows aliases hcap
                have context := hc.pushWith frozen estimate S stable.term frozenRows inside semantic
                  none (fun _ h => by cases h) elemHead helemHead
                have hvars : LetAnalysis.VarsOkFormula (Fin.cases true active)
                    (fun i => (c.push frozen estimate true none elemHead).varRigid[i]) a := by
                  simpa only [Context.push, LexicalRows.pushBool_fun] using varsBodyRigid
                exact FormulaObservation.letSet hS (ih.formula context a result bodyBound hvars hr)

end Expressions
end ClaferCompiler.Correctness.Behavioral.Full
