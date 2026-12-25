module

public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsPreservation
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsPredicates
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsPresence
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsFilteredFoldStep
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsFormulaQuantifiers

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full.Expressions
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full
open Backend.Alloy.Behavioral.Full.Expressions
open IR.Behavioral

namespace PredicateStep
variable {v : IR.BehavioralStructural.Validated k} {b : Expression.Ranges.Inputs k}
  {s : Schema} {τ : Trace} {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)}
  {labels : Fin o ↪ Nat} {c : Context n} {ρ : Clafer.Behavioral.Environment (Completion o) n}
  {e : Environment} {t : Nat} {lets : LetEnv} {active : Fin n → Bool} {next : Pass k} {fuel : Nat}

private theorem neg_some_iff_empty {w : Nat} {rem : Rel} {R : Set (Completion o)}
    (hrows : Mixed.Unary (completionAtom labels) R (rem.eval s w τ e t lets)) :
    (Formula.unary .neg (.mult .some rem)).Holds s w τ e t lets ↔ R = ∅ := by
  rw [Encoding.holds_neg (.mult .some rem)]
  constructor
  · intro hno
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hmem : [completionAtom labels x] ∈ (rem.eval s w τ e t lets).eraseDups :=
      List.mem_eraseDups.mpr ((hrows _).mpr ⟨x, hx, rfl⟩)
    apply hno
    change Backend.Alloy.Multiplicity.holds .some (rem.eval s w τ e t lets).eraseDups.length = true
    simp [Backend.Alloy.Multiplicity.holds, List.length_pos_of_mem hmem]
  · intro hempty hsome
    subst hempty
    change Backend.Alloy.Multiplicity.holds .some (rem.eval s w τ e t lets).eraseDups.length = true at hsome
    simp only [Backend.Alloy.Multiplicity.holds, decide_eq_true_eq] at hsome
    cases hr : (rem.eval s w τ e t lets).eraseDups with
    | nil => simp [hr] at hsome
    | cons row _ =>
      have hmem : row ∈ rem.eval s w τ e t lets := List.mem_eraseDups.mp (by simp [hr])
      obtain ⟨x, hx, _⟩ := (hrows row).mp hmem
      exact hx

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem wrapFormula_holds {w : Nat} (depth : Nat) :
    ∀ {rem : Rel} {p : Formula} {e : Environment} {R : Set (Completion o)},
      rem.Term → p.Built →
      Mixed.Unary (completionAtom labels) R (rem.eval s w τ e t lets) →
      ((wrapFormula depth rem p).Holds s w τ e t lets ↔
        ∃ xs : List (Completion o), xs.length = depth ∧ xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ R) ∧
          p.Holds s w τ (xs.reverse.map (completionAtom labels) ++ e) t lets) := by
  induction depth with
  | zero =>
    intro rem p e R _ hp hrows
    change (Formula.binary .conj (.unary .neg (.mult .some rem)) p).Holds s w τ e t lets ↔ _
    rw [Encoding.holds_and (.unary .neg (.mult .some rem)) hp, neg_some_iff_empty hrows]
    constructor
    · rintro ⟨rfl, hph⟩
      exact ⟨[], rfl, List.nodup_nil, by simp, hph⟩
    · rintro ⟨xs, hlen, _, hmem, hph⟩
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      refine ⟨?_, hph⟩
      ext x
      simpa using (hmem x).symm
  | succ d ih =>
    intro rem p e R hrem hp hrows
    change (Formula.exists_ rem (wrapFormula d (.diff (Backend.Alloy.Behavioral.shift 1 rem) (.var 0)) p)).Holds s w τ e t lets ↔ _
    rw [Mixed.exists_unary (SyntaxBuilt.wrapFormula_built d _ hp) hrows]
    constructor
    · rintro ⟨x, hxR, hinner⟩
      have hrem' : (Rel.diff (Backend.Alloy.Behavioral.shift 1 rem) (.var 0)).Term :=
        .diff (shift_term hrem 1) (.var 0)
      have hshift : Mixed.Unary (completionAtom labels) R
          ((Backend.Alloy.Behavioral.shift 1 rem).eval s w τ (completionAtom labels x :: e) t lets) := by
        simpa [List.length_singleton] using
          (shift_eval hrem s w τ [completionAtom labels x] e t (lets := lets)).symm ▸ hrows
      have hvar : Mixed.Unary (completionAtom labels) {x}
          ((Rel.var 0).eval s w τ (completionAtom labels x :: e) t lets) :=
        Mixed.unary_singleton x
      have hrows' : Mixed.Unary (completionAtom labels) (R \ {x})
          ((Rel.diff (Backend.Alloy.Behavioral.shift 1 rem) (.var 0)).eval s w τ (completionAtom labels x :: e) t lets) :=
        Mixed.unary_diff (completionAtom labels).injective (shift_term hrem 1) (.var 0) hshift hvar
      obtain ⟨ys, hlen, hnodup, hmem, hph⟩ := (ih hrem' hp hrows').mp hinner
      refine ⟨x :: ys, by simp [hlen], List.nodup_cons.mpr ⟨fun hx => ((hmem x).mp hx).2 rfl, hnodup⟩, ?_, ?_⟩
      · intro y
        by_cases hyx : y = x
        · subst hyx; simp [hxR]
        · simp [hyx, hmem y]
      · simpa [List.reverse_cons, List.map_append, List.append_assoc] using hph
    · rintro ⟨xs, hlen, hnodup, hmem, hph⟩
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        have hxR : x ∈ R := (hmem x).mp List.mem_cons_self
        obtain ⟨hxny, hnodup_ys⟩ := List.nodup_cons.mp hnodup
        have hrem' : (Rel.diff (Backend.Alloy.Behavioral.shift 1 rem) (.var 0)).Term :=
          .diff (shift_term hrem 1) (.var 0)
        have hshift : Mixed.Unary (completionAtom labels) R
            ((Backend.Alloy.Behavioral.shift 1 rem).eval s w τ (completionAtom labels x :: e) t lets) := by
          simpa [List.length_singleton] using
            (shift_eval hrem s w τ [completionAtom labels x] e t (lets := lets)).symm ▸ hrows
        have hvar : Mixed.Unary (completionAtom labels) {x}
            ((Rel.var 0).eval s w τ (completionAtom labels x :: e) t lets) :=
          Mixed.unary_singleton x
        have hrows' : Mixed.Unary (completionAtom labels) (R \ {x})
            ((Rel.diff (Backend.Alloy.Behavioral.shift 1 rem) (.var 0)).eval s w τ (completionAtom labels x :: e) t lets) :=
          Mixed.unary_diff (completionAtom labels).injective (shift_term hrem 1) (.var 0) hshift hvar
        refine ⟨x, hxR, (ih hrem' hp hrows').mpr ⟨ys, by simpa using hlen, hnodup_ys, ?_, ?_⟩⟩
        · intro y
          constructor
          · intro hy
            exact ⟨(hmem y).mp (List.mem_cons_of_mem _ hy), fun heq => hxny (heq ▸ hy)⟩
          · rintro ⟨hyR, hyne⟩
            rcases List.mem_cons.mp ((hmem y).mpr hyR) with rfl | hy
            · exact (hyne rfl).elim
            · exact hy
        · simpa [List.reverse_cons, List.map_append, List.append_assoc] using hph

private theorem component_orPartial (a b : Backend.Alloy.Behavioral.Partial.Translation)
    (part : Option (Option Bool)) :
    component (orPartial a b) part = .binary .disj (component a part) (component b part) := by
  cases part with
  | none => rfl
  | some sign => cases sign with
    | none => rfl
    | some sign => cases sign <;> rfl

private theorem component_emptyPartial (part : Option (Option Bool)) :
    component emptyPartial part = .falsity := by
  cases part with
  | none => rfl
  | some sign => cases sign with
    | none => rfl
    | some sign => cases sign <;> rfl

private theorem orPartial_foldr_component {w : Nat}
    (ps : List Backend.Alloy.Behavioral.Partial.Translation)
    (hp : ∀ p ∈ ps, Partial.Built p) (part : Option (Option Bool)) :
    (component (ps.foldr orPartial emptyPartial) part).Holds s w τ e t lets ↔
      ∃ p ∈ ps, (component p part).Holds s w τ e t lets := by
  induction ps with
  | nil =>
    simp only [List.foldr_nil, component_emptyPartial, List.not_mem_nil, false_and, exists_false, iff_false]
    intro h
    exact h
  | cons p ps ih =>
    have hp0 := component_built (hp p List.mem_cons_self) part
    have hps : ∀ q ∈ ps, Partial.Built q := fun q hq => hp q (List.mem_cons_of_mem _ hq)
    have hrest := component_built (SyntaxBuilt.orPartial_foldr_built ps hps) part
    simp only [List.foldr_cons, component_orPartial]
    rw [Encoding.holds_or hp0 hrest, ih hps]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨p, List.mem_cons_self, h⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
    · rintro ⟨q, hq, h⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

private theorem wrapPartial_component (depth : Nat) (rem : Rel)
    (p : Backend.Alloy.Behavioral.Partial.Translation) (part : Option (Option Bool)) :
    component (wrapPartial depth rem p) part = wrapFormula depth rem (component p part) := by
  cases part with
  | none => rfl
  | some sign => cases sign with
    | none => rfl
    | some sign => cases sign <;> rfl

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem quantifyExact_observation {w : Nat}
    {f : SemanticsBridge.Behavioral.Expression.Meaning (Completion o) n}
    {rem : Rel} {R : Set (Completion o)} {budget : Nat}
    {atDepth : Nat → Result Backend.Alloy.Behavioral.Partial.Translation}
    {result : Backend.Alloy.Behavioral.Partial.Translation}
    (hrem : rem.Term) (hrows : Mixed.Unary (completionAtom labels) R (rem.eval s w τ e t lets))
    (hfin : R.Finite) (hcard : R.ncard ≤ budget)
    (hbuilt : ∀ d, SyntaxBuilt.Success Partial.Built (atDepth d))
    (hsuccess : quantifyExact budget rem atDepth = .ok result)
    (hob : ∀ d p, atDepth d = .ok p → ∀ xs : List (Completion o),
      xs.length = d → xs.Nodup → (∀ x, x ∈ xs ↔ x ∈ R) →
      FormulaObservation s w τ (xs.reverse.map (completionAtom labels) ++ e) t σ
        SemanticsBridge.Behavioral.Expression.observation ρ f p lets) :
    FormulaObservation s w τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ f result lets := by
  let step : Nat → Result Backend.Alloy.Behavioral.Partial.Translation :=
    fun d => do let p ← atDepth d; return wrapPartial d rem p
  cases hm : (List.range (budget + 1)).mapM step with
  | error err =>
    change ((List.range (budget + 1)).mapM step >>= fun branches =>
      pure (branches.foldr orPartial emptyPartial)) = .ok result at hsuccess
    simp [hm, bind, Except.bind] at hsuccess
  | ok branches =>
    have eq : branches.foldr orPartial emptyPartial = result := by
      change ((List.range (budget + 1)).mapM step >>= fun branches =>
        pure (branches.foldr orPartial emptyPartial)) = .ok result at hsuccess
      simpa [hm, bind, Except.bind, pure, Except.pure] using hsuccess
    subst result
    have paired := mapM_ok step (List.range (budget + 1)) branches hm
    have hbranches : ∀ q ∈ branches, ∃ d ∈ List.range (budget + 1), ∃ p,
        atDepth d = .ok p ∧ q = wrapPartial d rem p := by
      clear hsuccess hm
      generalize List.range (budget + 1) = ds at paired
      induction paired with
      | nil => simp
      | @cons d q ds qs hdq _ ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · cases hp : atDepth d with
          | error err => simp [step, hp, bind, Except.bind] at hdq
          | ok p =>
            have hq : wrapPartial d rem p = x := by
              simpa [step, hp, bind, Except.bind, pure, Except.pure] using hdq
            exact ⟨d, List.mem_cons_self, p, hp, hq.symm⟩
        · obtain ⟨d', hd', p, hp, hq⟩ := ih x hx
          exact ⟨d', List.mem_cons_of_mem _ hd', p, hp, hq⟩
    have hcomplete : ∀ d ∈ List.range (budget + 1), ∃ p,
        atDepth d = .ok p ∧ wrapPartial d rem p ∈ branches := by
      clear hsuccess hm hbranches
      generalize List.range (budget + 1) = ds at paired
      induction paired with
      | nil => simp
      | @cons d q ds qs hdq _ ih =>
        intro d' hd'
        rcases List.mem_cons.mp hd' with hdd | hd'
        · subst hdd
          cases hp : atDepth d' with
          | error err => simp [step, hp, bind, Except.bind] at hdq
          | ok p =>
            have hq : wrapPartial d' rem p = q := by
              simpa [step, hp, bind, Except.bind, pure, Except.pure] using hdq
            refine ⟨p, rfl, ?_⟩
            rw [hq]
            exact List.mem_cons_self
        · obtain ⟨p, hp, hq⟩ := ih d' hd'
          exact ⟨p, hp, List.mem_cons_of_mem _ hq⟩
    have hbBranches : ∀ q ∈ branches, Partial.Built q := by
      intro q hq
      obtain ⟨d, _, p, hp, rfl⟩ := hbranches q hq
      exact SyntaxBuilt.wrapPartial_built d rem (hbuilt d p hp)
    let xs₀ : List (Completion o) := hfin.toFinset.toList
    have hxs₀_len : xs₀.length ≤ budget := by
      simpa only [xs₀, Finset.length_toList, ← Set.ncard_eq_toFinset_card R hfin] using hcard
    have hxs₀_nodup : xs₀.Nodup := Finset.nodup_toList _
    have hxs₀_mem : ∀ x, x ∈ xs₀ ↔ x ∈ R := by intro x; simp [xs₀]
    have hxs₀_range : xs₀.length ∈ List.range (budget + 1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le hxs₀_len)
    obtain ⟨p₀, hp₀, _⟩ := hcomplete xs₀.length hxs₀_range
    have hcomp_iff (part : Option (Option Bool)) :
        (component (branches.foldr orPartial emptyPartial) part).Holds s w τ e t lets ↔
          ∃ (d : Nat) (p : Backend.Alloy.Behavioral.Partial.Translation) (xs : List (Completion o)),
            atDepth d = .ok p ∧ xs.length = d ∧ xs.Nodup ∧ (∀ x, x ∈ xs ↔ x ∈ R) ∧
            (component p part).Holds s w τ (xs.reverse.map (completionAtom labels) ++ e) t lets := by
      rw [orPartial_foldr_component branches hbBranches part]
      constructor
      · rintro ⟨q, hq, hqh⟩
        obtain ⟨d, _, p, hp, rfl⟩ := hbranches q hq
        rw [wrapPartial_component,
          wrapFormula_holds d hrem (component_built (hbuilt d p hp) part) hrows] at hqh
        obtain ⟨xs, hlen, hnodup, hmem, hph⟩ := hqh
        exact ⟨d, p, xs, hp, hlen, hnodup, hmem, hph⟩
      · rintro ⟨d, p, xs, hp, hlen, hnodup, hmem, hph⟩
        have hd_le : d ≤ budget := by
          have hcard_eq : xs.length = R.ncard := by
            have hset : hfin.toFinset = xs.toFinset := by ext x; simpa using (hmem x).symm
            rw [Set.ncard_eq_toFinset_card R hfin, hset, List.toFinset_card_of_nodup hnodup]
          omega
        obtain ⟨p', hp', hq'⟩ := hcomplete d (List.mem_range.mpr (Nat.lt_succ_of_le hd_le))
        have hpp : p' = p := Except.ok.inj (hp'.symm.trans hp)
        subst p'
        refine ⟨wrapPartial d rem p, hq', ?_⟩
        rw [wrapPartial_component,
          wrapFormula_holds d hrem (component_built (hbuilt d p hp) part) hrows]
        exact ⟨xs, hlen, hnodup, hmem, hph⟩
    refine ⟨SyntaxBuilt.orPartial_foldr_built branches hbBranches, ?_, ?_, ?_, ?_⟩
    · change (component _ none).Holds s w τ e t lets ↔ _
      rw [hcomp_iff none]
      constructor
      · rintro ⟨d, p, xs, hp, hlen, hnodup, hmem, hdef⟩
        exact (hob d p hp xs hlen hnodup hmem).defined.mp hdef
      · intro hdef
        exact ⟨xs₀.length, p₀, xs₀, hp₀, rfl, hxs₀_nodup, hxs₀_mem,
          (hob xs₀.length p₀ hp₀ xs₀ rfl hxs₀_nodup hxs₀_mem).defined.mpr hdef⟩
    · intro hdef
      change (component _ (some none)).Holds s w τ e t lets ↔ _
      rw [hcomp_iff (some none)]
      constructor
      · rintro ⟨d, p, xs, hp, hlen, hnodup, hmem, hraw⟩
        exact (hob d p hp xs hlen hnodup hmem).raw hdef |>.mp hraw
      · intro hraw
        exact ⟨xs₀.length, p₀, xs₀, hp₀, rfl, hxs₀_nodup, hxs₀_mem,
          (hob xs₀.length p₀ hp₀ xs₀ rfl hxs₀_nodup hxs₀_mem).raw hdef |>.mpr hraw⟩
    · intro hdef
      change (component _ (some (some true))).Holds s w τ e t lets ↔ _
      rw [hcomp_iff (some (some true))]
      constructor
      · rintro ⟨d, p, xs, hp, hlen, hnodup, hmem, hpos⟩
        exact (hob d p hp xs hlen hnodup hmem).positive hdef |>.mp hpos
      · intro hpos
        exact ⟨xs₀.length, p₀, xs₀, hp₀, rfl, hxs₀_nodup, hxs₀_mem,
          (hob xs₀.length p₀ hp₀ xs₀ rfl hxs₀_nodup hxs₀_mem).positive hdef |>.mpr hpos⟩
    · intro hdef
      change (component _ (some (some false))).Holds s w τ e t lets ↔ _
      rw [hcomp_iff (some (some false))]
      constructor
      · rintro ⟨d, p, xs, hp, hlen, hnodup, hmem, hneg⟩
        exact (hob d p hp xs hlen hnodup hmem).negative hdef |>.mp hneg
      · intro hneg
        exact ⟨xs₀.length, p₀, xs₀, hp₀, rfl, hxs₀_nodup, hxs₀_mem,
          (hob xs₀.length p₀ hp₀ xs₀ rfl hxs₀_nodup hxs₀_mem).negative hdef |>.mpr hneg⟩

private theorem members_headRows {w : Nat} (xs : List (Completion o)) (depth : Nat)
    (hlen : xs.length = depth) :
    List.Forall₂
      (FoldSelections.HeadRows labels s w τ (xs.reverse.map (completionAtom labels) ++ e) lets)
      ((List.range depth).map fun i => Rel.var (depth - 1 - i)) xs := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [hlen], fun i hi₁ hi₂ => ?_⟩
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
  refine ⟨.var _, fun u row => ?_⟩
  have hi : i < depth := hlen ▸ hi₂
  have hidx : depth - 1 - i < (xs.reverse.map (completionAtom labels)).length := by
    simp [hlen]; omega
  have hget : (xs.reverse.map (completionAtom labels) ++ e)[depth - 1 - i]? =
      some (completionAtom labels xs[i]) := by
    rw [List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx]
    have hidx' : xs.length - 1 - (depth - 1 - i) = i := by omega
    simp only [List.getElem_map, List.getElem_reverse, hidx']
  have heval : (Rel.var (depth - 1 - i)).eval s w τ (xs.reverse.map (completionAtom labels) ++ e) u lets =
      [[completionAtom labels xs[i]]] := by
    change List.map (fun x => [x])
      ((xs.reverse.map (completionAtom labels) ++ e)[depth - 1 - i]?.toList) = _
    rw [hget]
    rfl
  rw [heval]
  constructor
  · intro hmem
    have heq : row = [completionAtom labels xs[i]] := List.mem_singleton.mp hmem
    exact ⟨xs[i], Set.mem_singleton _, heq⟩
  · rintro ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff.mp hx]
    exact List.mem_singleton.mpr rfl

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem lowerFilteredFold_observation
    (hm : ModelRows v b s τ σ labels)
    (ih : PassObservation v b s τ σ labels next) (ib : SyntaxBuilt.PassBuilt next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    {op : IR.BehavioralArithmetic.Fold} {dom : Expression.Collection k n}
    {filt : Expression.Formula k (n + 1)} {body : Expression.Integer k (n + 1)}
    {range : IR.Expr.Interval}
    (bound : Expression.Ranges.IntegerBound b c.estimates (.filteredFold op dom filt body) range)
    (varsDom : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) dom)
    (varsFilt : LetAnalysis.VarsOkFormula (Fin.cases true active) (Fin.cases true (fun i => c.varRigid[i])) filt)
    (varsBody : LetAnalysis.VarsOkInteger (Fin.cases true active) (Fin.cases true (fun i => c.varRigid[i])) body)
    {f : SemanticsBridge.Behavioral.Expression.Meaning (Completion o) n}
    {use : Nat → Context n → Value Integer → Result Backend.Alloy.Behavioral.Partial.Translation}
    {result : Backend.Alloy.Behavioral.Partial.Translation}
    (huseBuilt : ∀ depth sc val, Value.Built val → SyntaxBuilt.Success Partial.Built (use depth sc val))
    (hdefinedDom : f.Defined σ SemanticsBridge.Behavioral.Expression.observation ρ t →
      (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers dom ρ t).isSome)
    (huseObs : ∀ (pre : Environment) (val : Value Integer) (p : Backend.Alloy.Behavioral.Partial.Translation),
      IntegerObservation s b.width τ (pre ++ e) t
        (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
          (.filteredFold op dom filt body) ρ t) val lets →
      use pre.length (c.shift pre.length) val = .ok p →
      FormulaObservation s b.width τ (pre ++ e) t σ
        SemanticsBridge.Behavioral.Expression.observation ρ f p lets)
    (success : lowerFilteredFold b fuel next c op dom filt body use = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ f result lets := by
  cases bound with
  | filteredFold domBound filtBound bodyBound fits =>
    rename_i domEst bodyRange
    unfold lowerFilteredFold at success
    cases hr : collectionEstimate b fuel c dom with
    | error err => simp [hr, bind, Except.bind] at success
    | ok estimate =>
      have same := Expression.Ranges.collection_unique domBound (collectionEstimate_certificate hr)
      subst domEst
      have checked := collectionEstimate_certificate hr
      cases hd : next.collection c dom with
      | error err => simp [hr, hd, bind, Except.bind] at success
      | ok domainVal =>
        let depthFn : Rel → Nat → Result Backend.Alloy.Behavioral.Partial.Translation :=
          fun _ depth => do
            let shifted := c.shift depth
            let members := (List.range depth).map fun i => Rel.var (depth - 1 - i)
            let values ← members.mapM (FilteredFoldStep.memberStep next shifted estimate op filt body)
            use depth shifted (integerFold op values)
        have hmap : partialMapM domainVal (fun relation =>
            quantifyExact estimate.budget relation (depthFn relation)) = .ok result := by
          dsimp only [depthFn, FilteredFoldStep.memberStep]
          simp only [hr, hd, bind, Except.bind] at success
          exact success
        have hdomObs := ih.collection hc dom domainVal _ checked varsDom hd
        have hdepthBuilt : ∀ relation depth, SyntaxBuilt.Success Partial.Built (depthFn relation depth) := by
          intro relation depth
          apply SyntaxBuilt.bind (Q := Partial.Built)
            (SyntaxBuilt.mapM _ _ fun entry => FilteredFoldStep.memberStep_built ib entry)
          intro values hv
          exact huseBuilt depth _ _ (SyntaxBuilt.integerFold op values hv)
        apply partialMapM_observation domainVal _ result hdomObs.built
          (fun _ relation body _ hb =>
            SyntaxBuilt.quantifyExact_built estimate.budget relation (depthFn relation)
              (hdepthBuilt relation) body hb) hmap
        · intro hdef
          obtain ⟨S, hS⟩ := Option.isSome_iff_exists.mp (hdefinedDom hdef)
          exact hdomObs.complete S hS
        · intro relation q hrelM hq
          obtain ⟨S, hS, hterm, hrows⟩ := hdomObs.sound relation hrelM
          have hSbound := Ranges.collection_bound hm.ranges hc.ranges checked hS
          have hSinside := collection_inside hm hc checked hS
          apply quantifyExact_observation hterm hrows hSbound.finite hSbound.card
            (hdepthBuilt relation) hq
          intro depth p hp xs hlen hnodup hmem
          let pre : Environment := xs.reverse.map (completionAtom labels)
          have hpreLen : pre.length = depth := by simp [pre, hlen]
          have hcShift : LexicalRows v b s τ σ labels (c.shift depth) ρ (pre ++ e) t lets active := by
            simpa [hpreLen] using hc.shift pre
          have hheadRows := members_headRows (labels := labels) (s := s) (w := b.width) (τ := τ)
            (e := e) (lets := lets) xs depth hlen
          have hxsLen : xs.length ≤ estimate.budget := by
            have hset : hSbound.finite.toFinset = xs.toFinset := by ext x; simpa using (hmem x).symm
            have hcardEq : xs.length = S.ncard := by
              rw [Set.ncard_eq_toFinset_card S hSbound.finite, hset, List.toFinset_card_of_nodup hnodup]
            have hle := hSbound.card
            omega
          cases hvals : ((List.range depth).map fun i => Rel.var (depth - 1 - i)).mapM
              (FilteredFoldStep.memberStep next (c.shift depth) estimate op filt body) with
          | error err =>
            change (((List.range depth).map fun i => Rel.var (depth - 1 - i)).mapM
              (FilteredFoldStep.memberStep next (c.shift depth) estimate op filt body) >>=
              fun values => use depth (c.shift depth) (integerFold op values)) = .ok p at hp
            rw [hvals] at hp
            cases hp
          | ok values =>
            have huseEq : use pre.length (c.shift pre.length) (integerFold op values) = .ok p := by
              rw [hpreLen]
              change (((List.range depth).map fun i => Rel.var (depth - 1 - i)).mapM
                (FilteredFoldStep.memberStep next (c.shift depth) estimate op filt body) >>=
                fun values => use depth (c.shift depth) (integerFold op values)) = .ok p at hp
              rw [hvals] at hp
              exact hp
            have hmemOk : FilteredFoldStep.members next (c.shift depth) estimate op filt body
                ((List.range depth).map fun i => Rel.var (depth - 1 - i)) = .ok (integerFold op values) := by
              simp [FilteredFoldStep.members, hvals, bind, Except.bind, pure, Except.pure]
            have hfoldObs := FilteredFoldStep.members_observation hm ih hcShift filtBound bodyBound
              varsFilt varsBody (fun x hx => (hmem x).mp hx) hSinside hSbound hheadRows hxsLen fits hmemOk
            have hsrcEq : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                (.filteredFold op dom filt body) ρ t =
                IntegerFold.sourceValue op (xs.map fun x =>
                  Clafer.Behavioral.FilteredAggregate.guardedTerm (SemanticsBridge.BehavioralArithmetic.fold op)
                    (Clafer.Behavioral.FilteredAggregate.formulaObservation σ
                      SemanticsBridge.Behavioral.Expression.observation
                      (SemanticsBridge.Behavioral.Expression.formula (Sets.model v) σ completeIntegers filt) ρ t x)
                    (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers body (ρ.push {x}) t)) := by
              rw [SemanticsBridge.Behavioral.Expression.integer_filteredFold_eq_guarded, hS, Option.bind_some]
              exact FilteredFoldStep.fold_single_sourceValue ⟨hnodup, hmem⟩ op _
            rw [← hsrcEq] at hfoldObs
            exact huseObs pre (integerFold op values) p hfoldObs huseEq

private theorem integerComparePair_observation {cmp : Backend.Alloy.Comparison}
    {cmpSem : Int → Int → Prop}
    (hcmp : ∀ i j, cmp.holds i j = true ↔ cmpSem i j)
    {x y : Value Integer} {srcL srcR : Option Int}
    (hx : IntegerObservation s b.width τ e t srcL x lets)
    (hy : IntegerObservation s b.width τ e t srcR y lets) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (.atom (fun _ _ => Clafer.Constraints.lift₂ cmpSem srcL srcR))
      ((x.pair y).predicate fun pair => .compare cmp pair.1 pair.2) lets := by
  apply FormulaObservation.predicate _ (x.pair y) (fun pair => .compare cmp pair.1 pair.2)
    (Value.pair_built x y hx.built hy.built) (fun _ => .compare cmp _ _)
  · rintro ⟨r, u⟩ pair
    obtain ⟨hr, hu⟩ := (Value.pair_meaning x y hx.built hy.built).mp pair
    obtain ⟨a, ha, _, rA⟩ := hx.sound r hr
    obtain ⟨d, hd, _, uD⟩ := hy.sound u hu
    refine ⟨cmpSem a d, ?_, ?_⟩
    · change Clafer.Constraints.lift₂ cmpSem srcL srcR = some (cmpSem a d)
      simp [Clafer.Constraints.lift₂, ha, hd]
    · change (∃ i j, r.eval s b.width τ e t lets = some i ∧ u.eval s b.width τ e t lets = some j ∧
        cmp.holds i j = true) ↔ cmpSem a d
      simp [rA, uD, hcmp]
  · intro P hP
    change Clafer.Constraints.lift₂ cmpSem srcL srcR = some P at hP
    cases hL : srcL with
    | none => simp [hL, Clafer.Constraints.lift₂] at hP
    | some a =>
      cases hR : srcR with
      | none => simp [hL, hR, Clafer.Constraints.lift₂] at hP
      | some d =>
        obtain ⟨r, hr⟩ := hx.complete a hL
        obtain ⟨u, hu⟩ := hy.complete d hR
        exact ⟨(r, u), (Value.pair_meaning x y hx.built hy.built).mpr ⟨hr, hu⟩⟩

private theorem integerCollectionPair_observation
    (hm : ModelRows v b s τ σ labels)
    {x : Value Integer} {y : Value Rel}
    {srcInt : Option Int} {srcCol : Option (Set (Completion o))}
    {range : IR.Expr.Interval}
    (hx : IntegerObservation s b.width τ e t srcInt x lets)
    (hy : CollectionObservation s b.width τ e t (completionAtom labels) srcCol y lets)
    (hIntRange : ∀ z, srcInt = some z → range.Contains z ∧ Backend.Alloy.fitsInt b.width z = true)
    (hColRange : ∀ S, srcCol = some S → ∀ z, Sum.inr z ∈ S →
      range.Contains z ∧ Backend.Alloy.fitsInt b.width z = true) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (.atom (fun _ _ => Clafer.Constraints.lift₂ (· = ·)
        (srcInt.map fun z => ({completeIntegers.encode z} : Set (Completion o))) srcCol))
      ((x.pair y).predicate fun pair =>
        .binary .conj (.binary .conj (.mult .one pair.2) (.subset pair.2 .ints))
          (.compare .eq pair.1 (.scalar range.lower range.upper pair.2))) lets := by
  apply FormulaObservation.predicate _ (x.pair y)
    (fun pair => .binary .conj (.binary .conj (.mult .one pair.2) (.subset pair.2 .ints))
      (.compare .eq pair.1 (.scalar range.lower range.upper pair.2)))
    (Value.pair_built x y hx.built hy.built)
    (fun _ => .binary .conj (.binary .conj (.mult _ _) (.subset _ _)) (.compare _ _ _))
  · rintro ⟨term, rel⟩ pair
    obtain ⟨hterm, hrel⟩ := (Value.pair_meaning x y hx.built hy.built).mp pair
    obtain ⟨z, hz, _, htermEval⟩ := hx.sound term hterm
    obtain ⟨S, hS, _, hrows⟩ := hy.sound rel hrel
    refine ⟨({completeIntegers.encode z} : Set (Completion o)) = S, ?_, ?_⟩
    · change Clafer.Constraints.lift₂ (· = ·)
        (srcInt.map fun z => ({completeIntegers.encode z} : Set (Completion o))) srcCol = some _
      simp [Clafer.Constraints.lift₂, hz, hS]
    · rw [Encoding.holds_and (.binary .conj (.mult .one rel) (.subset rel .ints)) (.compare .eq _ _),
        extract_guard rel (Mixed.unary_rows hrows) hm.positive hm.small,
        Mixed.unary_rowSet hrows, completionAtom_extract]
      constructor
      · rintro ⟨⟨yVal, hyExt, hyFit⟩, hcmp⟩
        have hS_eq : S = {Sum.inr yVal} := (completeIntegers.extract_eq_some_iff S yVal).mp hyExt
        obtain ⟨⟨lo, hi⟩, _⟩ := hColRange S hS yVal (by simp [hS_eq])
        have hscalar := completed_extract_some labels S rel (Mixed.unary_rows hrows)
          (Mixed.unary_rowSet hrows) hyExt lo hi hyFit
        change ∃ i j, term.eval s b.width τ e t lets = some i ∧
          (Integer.scalar range.lower range.upper rel).eval s b.width τ e t lets = some j ∧
          (Backend.Alloy.Comparison.eq).holds i j = true at hcmp
        obtain ⟨i, j, hiEval, hjEval, hij⟩ := hcmp
        rw [htermEval] at hiEval
        rw [hscalar] at hjEval
        have hiz : i = z := Option.some.inj hiEval.symm
        have hjy : j = yVal := Option.some.inj hjEval.symm
        subst i
        subst j
        have hzy : z = yVal := by simpa [Backend.Alloy.Comparison.holds] using hij
        subst yVal
        exact hS_eq.symm
      · intro hEq
        have hS_eq : S = {Sum.inr z} := hEq.symm
        have hzExt : completeIntegers.extract S = some z :=
          (completeIntegers.extract_eq_some_iff S z).mpr hS_eq
        obtain ⟨⟨lo, hi⟩, hzFit⟩ := hIntRange z hz
        refine ⟨⟨z, hzExt, hzFit⟩, ?_⟩
        have hscalar := completed_extract_some labels S rel (Mixed.unary_rows hrows)
          (Mixed.unary_rowSet hrows) hzExt lo hi hzFit
        change ∃ i j, term.eval s b.width τ e t lets = some i ∧
          (Integer.scalar range.lower range.upper rel).eval s b.width τ e t lets = some j ∧
          (Backend.Alloy.Comparison.eq).holds i j = true
        exact ⟨z, z, htermEval, hscalar, by simp [Backend.Alloy.Comparison.holds]⟩
  · intro P hP
    change Clafer.Constraints.lift₂ (· = ·)
      (srcInt.map fun z => ({completeIntegers.encode z} : Set (Completion o))) srcCol = some P at hP
    cases hZ : srcInt with
    | none => simp [hZ, Clafer.Constraints.lift₂] at hP
    | some z =>
      cases hS : srcCol with
      | none => simp [hZ, hS, Clafer.Constraints.lift₂] at hP
      | some S =>
        obtain ⟨term, hterm⟩ := hx.complete z hZ
        obtain ⟨rel, hrel⟩ := hy.complete S hS
        exact ⟨(term, rel), (Value.pair_meaning x y hx.built hy.built).mpr ⟨hterm, hrel⟩⟩

private theorem lowerIntegerCompare_fallback
    (ih : PassObservation v b s τ σ labels next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    {cmp : Backend.Alloy.Comparison} {cmpSem : Int → Int → Prop}
    (hcmp : ∀ i j, cmp.holds i j = true ↔ cmpSem i j)
    {a d : Expression.Integer k n} {rA rD : IR.Expr.Interval}
    (left : Expression.Ranges.IntegerBound b c.estimates a rA)
    (right : Expression.Ranges.IntegerBound b c.estimates d rD)
    (varsA : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) a)
    (varsD : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) d)
    (success : (next.integer c a >>= fun x => next.integer c d >>= fun y =>
      pure ((x.pair y).predicate fun pair => .compare cmp pair.1 pair.2)) = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (.atom (fun _ _ => Clafer.Constraints.lift₂ cmpSem
        (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers a ρ t)
        (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers d ρ t)))
      result lets := by
  cases hx : next.integer c a with
  | error err => simp [hx, bind, Except.bind] at success
  | ok x =>
    cases hy : next.integer c d with
    | error err => simp [hx, hy, bind, Except.bind] at success
    | ok y =>
      have eq : ((x.pair y).predicate fun pair => .compare cmp pair.1 pair.2) = result := by
        simpa [hx, hy, bind, Except.bind, pure, Except.pure] using success
      subst result
      exact integerComparePair_observation hcmp
        (ih.integer hc a x _ left varsA hx)
        (ih.integer hc d y _ right varsD hy)

private theorem integerScalarCompare_observation
    {cmp : Backend.Alloy.Comparison} {cmpSem : Int → Int → Prop}
    (hcmp : ∀ i j, cmp.holds i j = true ↔ cmpSem i j)
    {val : Value Integer} {src : Option Int} {aRange : IR.Expr.Interval}
    {atom : Atom} {pre : Environment} {kVal : Int}
    (hval : IntegerObservation s b.width τ (pre ++ (atom :: e)) t src val lets)
    (hscalar : (Integer.scalar aRange.lower aRange.upper (.var pre.length)).eval
      s b.width τ (pre ++ (atom :: e)) t lets = some kVal)
    (leftSide : Bool) :
    FormulaObservation s b.width τ (pre ++ (atom :: e)) t σ
      SemanticsBridge.Behavioral.Expression.observation ρ
      (.atom (fun _ _ => src.map fun z => if leftSide then cmpSem z kVal else cmpSem kVal z))
      (val.predicate fun x =>
        if leftSide then .compare cmp x (.scalar aRange.lower aRange.upper (.var pre.length))
        else .compare cmp (.scalar aRange.lower aRange.upper (.var pre.length)) x) lets := by
  apply FormulaObservation.predicate _ val _ hval.built
    (fun _ => by split <;> exact .compare cmp _ _)
  · intro r hr
    obtain ⟨z, hz, _, rZ⟩ := hval.sound r hr
    refine ⟨if leftSide then cmpSem z kVal else cmpSem kVal z, ?_, ?_⟩
    · change src.map _ = some _
      simp [hz]
    · cases leftSide <;>
        change (∃ i j, _ ∧ _ ∧ cmp.holds i j = true) ↔ _ <;>
        simp [rZ, hscalar, hcmp]
  · intro P hP
    change src.map _ = some P at hP
    obtain ⟨z, hz, _⟩ := Option.map_eq_some_iff.mp hP
    exact hval.complete z hz

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem lowerIntegerCompare_observation
    (hm : ModelRows v b s τ σ labels)
    (ih : PassObservation v b s τ σ labels next) (ib : SyntaxBuilt.PassBuilt next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    {cmp : Backend.Alloy.Comparison} {cmpSem : Int → Int → Prop}
    (hcmp : ∀ i j, cmp.holds i j = true ↔ cmpSem i j)
    {a d : Expression.Integer k n} {rA rD : IR.Expr.Interval}
    (left : Expression.Ranges.IntegerBound b c.estimates a rA)
    (right : Expression.Ranges.IntegerBound b c.estimates d rD)
    (varsA : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) a)
    (varsD : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) d)
    (success : lowerIntegerCompare b fuel next c cmp a d = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (.atom (fun _ _ => Clafer.Constraints.lift₂ cmpSem
        (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers a ρ t)
        (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers d ρ t)))
      result lets := by
  unfold lowerIntegerCompare at success
  split at success
  · rename_i op dom filt body
    have varsDom : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) dom :=
      varsA.step fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.1
    have varsFilt : LetAnalysis.VarsOkFormula (Fin.cases true active) (Fin.cases true (fun i => c.varRigid[i])) filt :=
      varsA.push_rigid fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.2
    have varsBody : LetAnalysis.VarsOkInteger (Fin.cases true active) (Fin.cases true (fun i => c.varRigid[i])) body :=
      varsA.push_rigid fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.2
    split at success
    · rename_i op2 dom2 filt2 body2
      have varsDom2 : LetAnalysis.VarsOkCollection active (fun i => (c.shift 1).varRigid[i]) dom2 :=
        varsD.step fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.1
      have varsFilt2 : LetAnalysis.VarsOkFormula (Fin.cases true active)
          (Fin.cases true (fun i => (c.shift 1).varRigid[i])) filt2 :=
        varsD.push_rigid fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.2
      have varsBody2 : LetAnalysis.VarsOkInteger (Fin.cases true active)
          (Fin.cases true (fun i => (c.shift 1).varRigid[i])) body2 :=
        varsD.push_rigid fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.2
      cases haR : integerEstimate b fuel c (.filteredFold op dom filt body) with
      | error err => simp [haR, bind, Except.bind] at success
      | ok aRange =>
        have sameA := Expression.Ranges.integer_unique left (integerEstimate_certificate haR)
        rw [sameA] at left
        have hfitA : aRange.fits b.width = true := Expression.Ranges.integer_fits left
        have hordA : aRange.lower ≤ aRange.upper := by
          simp only [IR.Expr.Interval.fits, decide_eq_true_eq] at hfitA
          exact hfitA.2.2.1
        cases hlhs : lowerFilteredFold b fuel next (c.shift 1) op dom filt body (fun depth _ lhs =>
            pure (lhs.predicate fun x =>
              .compare .eq x (.scalar aRange.lower aRange.upper (.var depth)))) with
        | error err => simp [haR, hlhs, bind, Except.bind] at success
        | ok lhsEq =>
          cases hrhs : lowerFilteredFold b fuel next (c.shift 1) op2 dom2 filt2 body2 (fun depth _ rhs =>
              pure (rhs.predicate fun y =>
                .compare cmp (.scalar aRange.lower aRange.upper (.var depth)) y)) with
          | error err => simp [haR, hlhs, hrhs, bind, Except.bind] at success
          | ok rhsCmp =>
            have eqRes : Backend.Alloy.Behavioral.Partial.atom
                (.exists_ .ints (.binary .conj lhsEq.defined rhsCmp.defined))
                (.exists_ .ints (.binary .conj lhsEq.truth.raw rhsCmp.truth.raw)) = result := by
              change ((do
                let aRange ← integerEstimate b fuel c (.filteredFold op dom filt body)
                let lhsEq ← lowerFilteredFold b fuel next (c.shift 1) op dom filt body fun depth _ lhs =>
                  return lhs.predicate fun x =>
                    .compare .eq x (.scalar aRange.lower aRange.upper (.var depth))
                let rhsCmp ← lowerFilteredFold b fuel next (c.shift 1) op2 dom2 filt2 body2 fun depth _ rhs =>
                  return rhs.predicate fun y =>
                    .compare cmp (.scalar aRange.lower aRange.upper (.var depth)) y
                return Backend.Alloy.Behavioral.Partial.atom
                  (.exists_ .ints (.binary .conj lhsEq.defined rhsCmp.defined))
                  (.exists_ .ints (.binary .conj lhsEq.truth.raw rhsCmp.truth.raw))) = .ok result) at success
              rw [haR] at success
              dsimp only [bind, Except.bind] at success
              rw [hlhs] at success
              dsimp only [bind, Except.bind] at success
              rw [hrhs] at success
              exact Except.ok.inj success
            subst result
            have hscalarAt (atom : Atom) (pre : Environment) :
                (Integer.scalar aRange.lower aRange.upper (.var pre.length)).eval
                  s b.width τ (pre ++ (atom :: e)) t lets =
                some (scalarValue aRange.lower aRange.upper [[atom]]) := by
              have hvar : (Rel.var pre.length).eval s b.width τ (pre ++ (atom :: e)) t lets = [[atom]] := by
                change ((pre ++ (atom :: e))[pre.length]?).toList.map (fun x => [x]) = [[atom]]
                simp
              have hrange : aRange.Contains (scalarValue aRange.lower aRange.upper [[atom]]) := by
                cases atom with
                | object _ => exact ⟨le_refl _, hordA⟩
                | integer z =>
                  change aRange.lower ≤ (if aRange.lower ≤ z && z ≤ aRange.upper then z else aRange.lower) ∧
                    (if aRange.lower ≤ z && z ≤ aRange.upper then z else aRange.lower) ≤ aRange.upper
                  split
                  · rename_i hc
                    simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc
                  · exact ⟨le_refl _, hordA⟩
              have hfitK := interval_fits_value aRange hfitA hrange
              change Backend.Alloy.boundedInt b.width
                (scalarValue aRange.lower aRange.upper ((Rel.var pre.length).eval s b.width τ (pre ++ (atom :: e)) t lets)) = _
              rw [hvar]
              exact (Backend.Alloy.boundedInt_some_iff b.width _).mpr hfitK
            have hlhsObs (atom : Atom) :
                FormulaObservation s b.width τ (atom :: e) t σ
                  SemanticsBridge.Behavioral.Expression.observation ρ
                  (.atom (fun _ _ => (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ
                    completeIntegers (.filteredFold op dom filt body) ρ t).map fun z =>
                      z = scalarValue aRange.lower aRange.upper [[atom]])) lhsEq lets := by
              apply lowerFilteredFold_observation hm ih ib (hc.shift [atom]) left varsDom varsFilt varsBody
                (fun _ _ val hval => SyntaxBuilt.pure (SyntaxBuilt.predicate val _ hval (fun _ => .compare .eq _ _)))
                ?_ ?_ hlhs
              · intro hdef
                obtain ⟨P, hP⟩ := hdef
                cases hL : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                    (.filteredFold op dom filt body) ρ t with
                | none => simp [SemanticsBridge.Behavioral.Expression.observation, hL] at hP
                | some _ =>
                  rw [SemanticsBridge.Behavioral.Expression.integer_filteredFold] at hL
                  obtain ⟨S, hS, _⟩ := Option.bind_eq_some_iff.mp hL
                  simp [hS]
              · intro pre val p hvalObs hp
                have eqp : (val.predicate fun x =>
                    .compare .eq x (.scalar aRange.lower aRange.upper (.var pre.length))) = p := by
                  simpa [pure, Except.pure] using hp
                subst p
                simpa using integerScalarCompare_observation
                  (cmp := .eq) (cmpSem := (· = ·)) (fun i j => by simp [Backend.Alloy.Comparison.holds])
                  hvalObs (hscalarAt atom pre) true
            have hrhsObs (atom : Atom) :
                FormulaObservation s b.width τ (atom :: e) t σ
                  SemanticsBridge.Behavioral.Expression.observation ρ
                  (.atom (fun _ _ => (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ
                    completeIntegers (.filteredFold op2 dom2 filt2 body2) ρ t).map fun z =>
                      cmpSem (scalarValue aRange.lower aRange.upper [[atom]]) z)) rhsCmp lets := by
              apply lowerFilteredFold_observation hm ih ib (hc.shift [atom]) right varsDom2 varsFilt2 varsBody2
                (fun _ _ val hval => SyntaxBuilt.pure (SyntaxBuilt.predicate val _ hval (fun _ => .compare cmp _ _)))
                ?_ ?_ hrhs
              · intro hdef
                obtain ⟨P, hP⟩ := hdef
                cases hR : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                    (.filteredFold op2 dom2 filt2 body2) ρ t with
                | none => simp [SemanticsBridge.Behavioral.Expression.observation, hR] at hP
                | some _ =>
                  rw [SemanticsBridge.Behavioral.Expression.integer_filteredFold] at hR
                  obtain ⟨S, hS, _⟩ := Option.bind_eq_some_iff.mp hR
                  simp [hS]
              · intro pre val p hvalObs hp
                have eqp : (val.predicate fun y =>
                    .compare cmp (.scalar aRange.lower aRange.upper (.var pre.length)) y) = p := by
                  simpa [pure, Except.pure] using hp
                subst p
                simpa using integerScalarCompare_observation hcmp hvalObs (hscalarAt atom pre) false
            have hbuiltL : Partial.Built lhsEq := (hlhsObs (.integer aRange.lower)).built
            have hbuiltR : Partial.Built rhsCmp := (hrhsObs (.integer aRange.lower)).built
            have hintMem (z : Int) (hz : Backend.Alloy.fitsInt b.width z = true) :
                [Atom.integer z] ∈ Rel.ints.eval s b.width τ e t lets := by
              change [Atom.integer z] ∈ (integerAtoms b.width).map (fun x => [x])
              exact List.mem_map.mpr ⟨.integer z, (integerAtoms_fits b.width hm.positive hm.small z).mpr hz, rfl⟩
            have hfitLo : Backend.Alloy.fitsInt b.width aRange.lower = true :=
              interval_fits_value aRange hfitA ⟨le_refl _, hordA⟩
            apply FormulaObservation.atom
              (.exists_ .ints (.binary .conj hbuiltL.defined hbuiltR.defined))
              (.exists_ .ints (.binary .conj hbuiltL.truth.raw hbuiltR.truth.raw))
            · rw [Encoding.holds_exists (.binary .conj hbuiltL.defined hbuiltR.defined)]
              change (∃ atom, [atom] ∈ Rel.ints.eval s b.width τ e t lets ∧
                  (Formula.binary .conj lhsEq.defined rhsCmp.defined).Holds s b.width τ (atom :: e) t lets) ↔
                (Clafer.Constraints.lift₂ cmpSem
                  (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                    (.filteredFold op dom filt body) ρ t)
                  (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                    (.filteredFold op2 dom2 filt2 body2) ρ t)).isSome = true
              constructor
              · rintro ⟨atom, _, hconj⟩
                obtain ⟨hdL, hdR⟩ := (Encoding.holds_and hbuiltL.defined hbuiltR.defined).mp hconj
                obtain ⟨_, hL⟩ := (hlhsObs atom).defined.mp hdL
                obtain ⟨_, hR⟩ := (hrhsObs atom).defined.mp hdR
                obtain ⟨zL, hzL, _⟩ := Option.map_eq_some_iff.mp hL
                obtain ⟨zR, hzR, _⟩ := Option.map_eq_some_iff.mp hR
                simp [Clafer.Constraints.lift₂, hzL, hzR]
              · intro his
                obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp his
                cases hL : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                    (.filteredFold op dom filt body) ρ t with
                | none => simp [Clafer.Constraints.lift₂, hL] at hP
                | some zL =>
                  cases hR : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                      (.filteredFold op2 dom2 filt2 body2) ρ t with
                  | none => simp [Clafer.Constraints.lift₂, hL, hR] at hP
                  | some zR =>
                    refine ⟨.integer aRange.lower, hintMem aRange.lower hfitLo,
                      (Encoding.holds_and hbuiltL.defined hbuiltR.defined).mpr ⟨?_, ?_⟩⟩
                    · exact (hlhsObs (.integer aRange.lower)).defined.mpr
                        ⟨_, by change Option.map _ _ = some _; rw [hL]; rfl⟩
                    · exact (hrhsObs (.integer aRange.lower)).defined.mpr
                        ⟨_, by change Option.map _ _ = some _; rw [hR]; rfl⟩
            · intro P hP
              change Clafer.Constraints.lift₂ cmpSem
                (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                  (.filteredFold op dom filt body) ρ t)
                (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                  (.filteredFold op2 dom2 filt2 body2) ρ t) = some P at hP
              cases hL : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                  (.filteredFold op dom filt body) ρ t with
              | none => simp [Clafer.Constraints.lift₂, hL] at hP
              | some zL =>
                cases hR : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
                    (.filteredFold op2 dom2 filt2 body2) ρ t with
                | none => simp [Clafer.Constraints.lift₂, hL, hR] at hP
                | some zR =>
                  have hPeq : cmpSem zL zR = P := by
                    simpa [Clafer.Constraints.lift₂, hL, hR] using hP
                  subst hPeq
                  rw [Encoding.holds_exists (.binary .conj hbuiltL.truth.raw hbuiltR.truth.raw)]
                  constructor
                  · rintro ⟨atom, _, hconj⟩
                    obtain ⟨hrL, hrR⟩ := (Encoding.holds_and hbuiltL.truth.raw hbuiltR.truth.raw).mp hconj
                    have heqL : zL = scalarValue aRange.lower aRange.upper [[atom]] := by
                      have h := ((hlhsObs atom).raw
                        ⟨_, by change Option.map _ _ = some _; rw [hL]; rfl⟩).mp hrL
                      simpa [Clafer.Behavioral.Formula.raw, Clafer.Behavioral.PartialObservation.canonical,
                        Clafer.Behavioral.PartialObservation.complete,
                        SemanticsBridge.Behavioral.Expression.observation, hL] using h
                    have hcmpR : cmpSem (scalarValue aRange.lower aRange.upper [[atom]]) zR := by
                      have h := ((hrhsObs atom).raw
                        ⟨_, by change Option.map _ _ = some _; rw [hR]; rfl⟩).mp hrR
                      simpa [Clafer.Behavioral.Formula.raw, Clafer.Behavioral.PartialObservation.canonical,
                        Clafer.Behavioral.PartialObservation.complete,
                        SemanticsBridge.Behavioral.Expression.observation, hR] using h
                    rw [heqL]
                    exact hcmpR
                  · intro hcmpLR
                    have hcontL := Ranges.integer_bound hm.ranges hc.ranges left hL
                    have hfitL := interval_fits_value aRange hfitA hcontL
                    have hscaEq : scalarValue aRange.lower aRange.upper [[Atom.integer zL]] = zL :=
                      scalarValue_singleton [[Atom.integer zL]] rfl hcontL.1 hcontL.2
                    refine ⟨.integer zL, hintMem zL hfitL,
                      (Encoding.holds_and hbuiltL.truth.raw hbuiltR.truth.raw).mpr ⟨?_, ?_⟩⟩
                    · exact ((hlhsObs (.integer zL)).raw
                        ⟨_, by change Option.map _ _ = some _; rw [hL]; rfl⟩).mpr (by
                        simp [Clafer.Behavioral.Formula.raw, Clafer.Behavioral.PartialObservation.canonical,
                          Clafer.Behavioral.PartialObservation.complete,
                          SemanticsBridge.Behavioral.Expression.observation, hL, hscaEq])
                    · exact ((hrhsObs (.integer zL)).raw
                        ⟨_, by change Option.map _ _ = some _; rw [hR]; rfl⟩).mpr (by
                        simpa [Clafer.Behavioral.Formula.raw, Clafer.Behavioral.PartialObservation.canonical,
                          Clafer.Behavioral.PartialObservation.complete,
                          SemanticsBridge.Behavioral.Expression.observation, hR, hscaEq] using hcmpLR)
    · apply lowerFilteredFold_observation hm ih ib hc left varsDom varsFilt varsBody
        (fun _ sc val hval => SyntaxBuilt.bind (ib.integer sc d) fun r hr =>
          SyntaxBuilt.pure (SyntaxBuilt.predicate _ _ (Value.pair_built val r hval hr) (fun _ => .compare cmp _ _)))
        ?_ ?_ success
      · intro hdef
        obtain ⟨P, hP⟩ := hdef
        cases hL : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
            (.filteredFold op dom filt body) ρ t with
        | none => simp [SemanticsBridge.Behavioral.Expression.observation, hL, Clafer.Constraints.lift₂] at hP
        | some z =>
          rw [SemanticsBridge.Behavioral.Expression.integer_filteredFold] at hL
          obtain ⟨S, hS, _⟩ := Option.bind_eq_some_iff.mp hL
          simp [hS]
      · intro pre val p hvalObs hp
        cases hd : next.integer (c.shift pre.length) d with
        | error err => simp [hd, bind, Except.bind] at hp
        | ok y =>
          have eq : ((val.pair y).predicate fun pair => .compare cmp pair.1 pair.2) = p := by
            simpa [hd, bind, Except.bind, pure, Except.pure] using hp
          subst p
          have hcShift := hc.shift pre
          have hy := ih.integer hcShift d y _ right varsD hd
          exact integerComparePair_observation hcmp hvalObs hy
  · split at success
    · rename_i op dom filt body
      have varsDom : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) dom :=
        varsD.step fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.1
      have varsFilt : LetAnalysis.VarsOkFormula (Fin.cases true active) (Fin.cases true (fun i => c.varRigid[i])) filt :=
        varsD.push_rigid fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.2
      have varsBody : LetAnalysis.VarsOkInteger (Fin.cases true active) (Fin.cases true (fun i => c.varRigid[i])) body :=
        varsD.push_rigid fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.2
      apply lowerFilteredFold_observation hm ih ib hc right varsDom varsFilt varsBody
        (fun _ sc val hval => SyntaxBuilt.bind (ib.integer sc a) fun l hl =>
          SyntaxBuilt.pure (SyntaxBuilt.predicate _ _ (Value.pair_built l val hl hval) (fun _ => .compare cmp _ _)))
        ?_ ?_ success
      · intro hdef
        obtain ⟨P, hP⟩ := hdef
        cases hL : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers a ρ t with
        | none => simp [SemanticsBridge.Behavioral.Expression.observation, hL, Clafer.Constraints.lift₂] at hP
        | some _ =>
          cases hR : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
              (.filteredFold op dom filt body) ρ t with
          | none => simp [SemanticsBridge.Behavioral.Expression.observation, hL, hR, Clafer.Constraints.lift₂] at hP
          | some z =>
            rw [SemanticsBridge.Behavioral.Expression.integer_filteredFold] at hR
            obtain ⟨S, hS, _⟩ := Option.bind_eq_some_iff.mp hR
            simp [hS]
      · intro pre val p hvalObs hp
        cases ha : next.integer (c.shift pre.length) a with
        | error err => simp [ha, bind, Except.bind] at hp
        | ok x =>
          have eq : ((x.pair val).predicate fun pair => .compare cmp pair.1 pair.2) = p := by
            simpa [ha, bind, Except.bind, pure, Except.pure] using hp
          subst p
          have hcShift := hc.shift pre
          have hx := ih.integer hcShift a x _ left varsA ha
          exact integerComparePair_observation hcmp hx hvalObs
    · exact lowerIntegerCompare_fallback ih hc hcmp left right varsA varsD success

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem lowerIntegerCollectionEqual_observation
    (hm : ModelRows v b s τ σ labels)
    (ih : PassObservation v b s τ σ labels next) (ib : SyntaxBuilt.PassBuilt next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    {a : Expression.Integer k n} {d : Expression.Collection k n}
    {rA : IR.Expr.Interval} {eD : Expression.Ranges.CollectionEstimate}
    (left : Expression.Ranges.IntegerBound b c.estimates a rA)
    (right : Expression.Ranges.CollectionBound b c.estimates d eD)
    (varsA : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) a)
    (varsD : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) d)
    (success : lowerIntegerCollectionEqual b fuel next c a d = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (.atom (fun _ _ => Clafer.Constraints.lift₂ (· = ·)
        ((SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers a ρ t).map
          fun z => ({completeIntegers.encode z} : Set (Completion o)))
        (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers d ρ t)))
      result lets := by
  unfold lowerIntegerCollectionEqual at success
  cases haR : integerEstimate b fuel c a with
  | error err => simp [haR, bind, Except.bind] at success
  | ok aRange =>
    cases hdE : collectionEstimate b fuel c d with
    | error err => simp [haR, hdE, bind, Except.bind] at success
    | ok dEst =>
      have sameA := Expression.Ranges.integer_unique left (integerEstimate_certificate haR)
      subst rA
      have sameD := Expression.Ranges.collection_unique right (collectionEstimate_certificate hdE)
      subst eD
      have hIntRange : ∀ z, SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers a ρ t = some z →
          (Expression.Ranges.hull aRange dEst.values).Contains z ∧ Backend.Alloy.fitsInt b.width z = true := by
        intro z hz
        have hr := Ranges.integer_bound hm.ranges hc.ranges left hz
        exact ⟨⟨(min_le_left _ _).trans hr.1, hr.2.trans (le_max_left _ _)⟩,
          interval_fits_value _ (Expression.Ranges.integer_fits left) hr⟩
      have hColRange : ∀ S, SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers d ρ t = some S →
          ∀ z, Sum.inr z ∈ S →
          (Expression.Ranges.hull aRange dEst.values).Contains z ∧ Backend.Alloy.fitsInt b.width z = true := by
        intro S hS z hz
        have hr := (Ranges.collection_bound hm.ranges hc.ranges right hS).values _ hz ⟨z, rfl⟩
        exact ⟨⟨(min_le_right _ _).trans hr.1, hr.2.trans (le_max_right _ _)⟩,
          collection_inside hm hc right hS hz⟩
      simp only [haR, hdE, bind, Except.bind] at success
      split at success
      · rename_i op dom filt body
        have varsDom : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) dom :=
          varsA.step fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.1
        have varsFilt : LetAnalysis.VarsOkFormula (Fin.cases true active) (Fin.cases true (fun i => c.varRigid[i])) filt :=
          varsA.push_rigid fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.2
        have varsBody : LetAnalysis.VarsOkInteger (Fin.cases true active) (Fin.cases true (fun i => c.varRigid[i])) body :=
          varsA.push_rigid fun _ _ h => by simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.2
        apply lowerFilteredFold_observation hm ih ib hc left varsDom varsFilt varsBody
          (fun _ sc val hval => SyntaxBuilt.bind (ib.collection sc d) fun r hr =>
            SyntaxBuilt.pure (SyntaxBuilt.predicate _ _ (Value.pair_built val r hval hr) (fun _ =>
              .binary .conj (.binary .conj (.mult _ _) (.subset _ _)) (.compare _ _ _))))
          ?_ ?_ success
        · intro hdef
          obtain ⟨P, hP⟩ := hdef
          cases hL : SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
              (.filteredFold op dom filt body) ρ t with
          | none => simp [SemanticsBridge.Behavioral.Expression.observation, hL, Clafer.Constraints.lift₂] at hP
          | some z =>
            rw [SemanticsBridge.Behavioral.Expression.integer_filteredFold] at hL
            obtain ⟨S, hS, _⟩ := Option.bind_eq_some_iff.mp hL
            simp [hS]
        · intro pre val p hvalObs hp
          cases hd : next.collection (c.shift pre.length) d with
          | error err => simp [hd, bind, Except.bind] at hp
          | ok y =>
            have eq : ((val.pair y).predicate fun pair =>
                .binary .conj (.binary .conj (.mult .one pair.2) (.subset pair.2 .ints))
                  (.compare .eq pair.1 (.scalar (Expression.Ranges.hull aRange dEst.values).lower
                    (Expression.Ranges.hull aRange dEst.values).upper pair.2))) = p := by
              simpa [hd, bind, Except.bind, pure, Except.pure] using hp
            subst p
            have hcShift := hc.shift pre
            have hy := ih.collection hcShift d y _ right varsD hd
            exact integerCollectionPair_observation hm hvalObs hy hIntRange hColRange
      · cases hx : next.integer c a with
        | error err => simp [hx] at success
        | ok x =>
          cases hy : next.collection c d with
          | error err => simp [hx, hy] at success
          | ok y =>
            have eq : ((x.pair y).predicate fun pair =>
                .binary .conj (.binary .conj (.mult .one pair.2) (.subset pair.2 .ints))
                  (.compare .eq pair.1 (.scalar (Expression.Ranges.hull aRange dEst.values).lower
                    (Expression.Ranges.hull aRange dEst.values).upper pair.2))) = result := by
              simpa [hx, hy, pure, Except.pure] using success
            subst result
            exact integerCollectionPair_observation hm
              (ih.integer hc a x _ left varsA hx)
              (ih.collection hc d y _ right varsD hy)
              hIntRange hColRange

private theorem equalCollections_observation
    (ih : PassObservation v b s τ σ labels next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    {a d : Expression.Collection k n} {eA eD : Expression.Ranges.CollectionEstimate}
    (left : Expression.Ranges.CollectionBound b c.estimates a eA)
    (right : Expression.Ranges.CollectionBound b c.estimates d eD)
    (varsL : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) a)
    (varsR : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) d)
    (success : (next.collection c a >>= fun x => next.collection c d >>= fun y =>
      pure ((x.pair y).predicate fun pair => .equal pair.1 pair.2)) = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (.atom (SemanticsBridge.Behavioral.Expression.predicate (Sets.model v) σ completeIntegers
        (.equal a d))) result lets := by
  cases hx : next.collection c a with
  | error err => simp [hx, bind, Except.bind] at success
  | ok x =>
    cases hy : next.collection c d with
    | error err => simp [hx, hy, bind, Except.bind] at success
    | ok y =>
      have eq : ((x.pair y).predicate fun pair => .equal pair.1 pair.2) = result := by
        simpa [hx, hy, bind, Except.bind, pure, Except.pure] using success
      subst result
      have ha := ih.collection hc a x _ left varsL hx
      have hd := ih.collection hc d y _ right varsR hy
      apply FormulaObservation.predicate _ (x.pair y) (fun pair => .equal pair.1 pair.2)
        (Value.pair_built x y ha.built hd.built) (fun _ => .equal _ _)
      · rintro ⟨r, u⟩ pair
        obtain ⟨hr, hu⟩ := (Value.pair_meaning x y ha.built hd.built).mp pair
        obtain ⟨S, hS, _, rS⟩ := ha.sound r hr
        obtain ⟨T, hT, _, uT⟩ := hd.sound u hu
        refine ⟨S = T, ?_, ?_⟩
        · change Clafer.Constraints.lift₂ (· = ·)
            (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers a ρ t)
            (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers d ρ t) = some _
          simp [Clafer.Constraints.lift₂, hS, hT]
        · exact Mixed.unary_equal (completionAtom labels).injective rS uT
      · intro P hP
        change Clafer.Constraints.lift₂ (· = ·)
          (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers a ρ t)
          (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers d ρ t) = some P at hP
        cases hS : SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers a ρ t with
        | none => simp [hS, Clafer.Constraints.lift₂] at hP
        | some S =>
          cases hT : SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers d ρ t with
          | none => simp [hT, Clafer.Constraints.lift₂] at hP
          | some T =>
            obtain ⟨r, hr⟩ := ha.complete S hS
            obtain ⟨u, hu⟩ := hd.complete T hT
            exact ⟨(r, u), (Value.pair_meaning x y ha.built hd.built).mpr ⟨hr, hu⟩⟩

private theorem lift₂_singleton_eq {x y : Option Int} :
    Clafer.Constraints.lift₂ (· = ·)
      (x.map fun z => ({(completeIntegers (o := o)).encode z} : Set (Completion o)))
      (y.map fun z => ({(completeIntegers (o := o)).encode z} : Set (Completion o))) =
    Clafer.Constraints.lift₂ (· = ·) x y := by
  cases x <;> cases y <;> simp [Clafer.Constraints.lift₂, completeIntegers]

private theorem lift₂_eq_comm {x y : Option (Set (Completion o))} :
    Clafer.Constraints.lift₂ (· = ·) x y = Clafer.Constraints.lift₂ (· = ·) y x := by
  cases x <;> cases y <;> simp [Clafer.Constraints.lift₂, eq_comm]

theorem atomObs_of_eq {w : Nat} {n₁ n₂ : Nat}
    {ρ₁ : Clafer.Behavioral.Environment (Completion o) n₁}
    {ρ₂ : Clafer.Behavioral.Environment (Completion o) n₂}
    {P : SemanticsBridge.Behavioral.Expression.Observed (Completion o) Prop n₁}
    {Q : SemanticsBridge.Behavioral.Expression.Observed (Completion o) Prop n₂}
    {res : Backend.Alloy.Behavioral.Partial.Translation}
    (heq : P ρ₁ t = Q ρ₂ t)
    (h : FormulaObservation s w τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ₁ (.atom P) res lets) :
    FormulaObservation s w τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ₂ (.atom Q) res lets := by
  refine ⟨h.built, ?_, ?_, ?_, ?_⟩
  · simpa [Clafer.Behavioral.Formula.Defined, SemanticsBridge.Behavioral.Expression.observation, heq] using h.defined
  · intro hdef
    have hdef' : (Clafer.Behavioral.Formula.atom P).Defined σ SemanticsBridge.Behavioral.Expression.observation ρ₁ t := by
      simpa [Clafer.Behavioral.Formula.Defined, SemanticsBridge.Behavioral.Expression.observation, heq] using hdef
    simpa [Clafer.Behavioral.Formula.raw, Clafer.Behavioral.PartialObservation.canonical,
      Clafer.Behavioral.PartialObservation.complete, SemanticsBridge.Behavioral.Expression.observation, heq] using h.raw hdef'
  · intro hdef
    have hdef' : (Clafer.Behavioral.Formula.atom P).Defined σ SemanticsBridge.Behavioral.Expression.observation ρ₁ t := by
      simpa [Clafer.Behavioral.Formula.Defined, SemanticsBridge.Behavioral.Expression.observation, heq] using hdef
    simpa [Clafer.Behavioral.Formula.denote, Clafer.Behavioral.PartialObservation.canonical,
      Clafer.Behavioral.PartialObservation.complete, SemanticsBridge.Behavioral.Expression.observation, heq] using h.positive hdef'
  · intro hdef
    have hdef' : (Clafer.Behavioral.Formula.atom P).Defined σ SemanticsBridge.Behavioral.Expression.observation ρ₁ t := by
      simpa [Clafer.Behavioral.Formula.Defined, SemanticsBridge.Behavioral.Expression.observation, heq] using hdef
    simpa [Clafer.Behavioral.Formula.denote, Clafer.Behavioral.PartialObservation.canonical,
      Clafer.Behavioral.PartialObservation.complete, SemanticsBridge.Behavioral.Expression.observation, heq] using h.negative hdef'

end PredicateStep

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem predicateStep {c : Context n} {active : Fin n → Bool} (model : ModelRows v b s τ σ labels)
    (ih : PassObservation v b s τ σ labels next) (ib : SyntaxBuilt.PassBuilt next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (bound : Expression.Ranges.PredicateBound b c.estimates a)
    (vars : LetAnalysis.VarsOkPredicate active (fun i => c.varRigid[i]) a)
    (success : (lowerStep v b fuel next).predicate c a = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (.atom (SemanticsBridge.Behavioral.Expression.predicate (Sets.model v) σ completeIntegers a)) result lets := by
  cases a with
  | inhabited a =>
    cases bound with
    | inhabited bound =>
      change (do let value ← next.collection c a; pure (value.predicate (.mult .some))) = .ok result at success
      cases hs : next.collection c a with
      | error error => rw [hs] at success; contradiction
      | ok value =>
        rw [hs] at success
        have same := Except.ok.inj success
        subst result
        have ha := ih.collection hc a value _ bound
          (vars.step fun _ _ h => h) hs
        apply FormulaObservation.predicate _ value (.mult .some) ha.built (fun _ => .mult _ _)
        · intro r hr
          obtain ⟨S, hS, _, rows⟩ := ha.sound r hr
          refine ⟨S.Nonempty, ?_, Mixed.unary_some rows⟩
          change (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers a ρ t).map Set.Nonempty = some S.Nonempty
          rw [hS]; rfl
        · intro P hP
          change (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers a ρ t).map Set.Nonempty = some P at hP
          obtain ⟨S, hS, _⟩ := Option.map_eq_some_iff.mp hP
          exact ha.complete S hS
  | equal a d =>
    cases bound with
    | equal left right =>
      have varsL : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) a :=
        vars.step fun _ _ h => by simp only [LetAnalysis.varUsedPredicate, Bool.or_eq_false_iff] at h; exact h.1
      have varsR : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) d :=
        vars.step fun _ _ h => by simp only [LetAnalysis.varUsedPredicate, Bool.or_eq_false_iff] at h; exact h.2
      dsimp only [lowerStep] at success
      split at success
      · rename_i a'
        cases left with
        | integer leftInt =>
          have varsA : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) a' :=
            varsL.step fun _ _ h => h
          split at success
          · rename_i d'
            cases right with
            | integer rightInt =>
              have varsD : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) d' :=
                varsR.step fun _ _ h => h
              have hob := PredicateStep.lowerIntegerCompare_observation model ih ib hc
                (cmp := .eq) (cmpSem := (· = ·))
                (fun i j => by simp [Backend.Alloy.Comparison.holds])
                leftInt rightInt varsA varsD success
              exact PredicateStep.atomObs_of_eq PredicateStep.lift₂_singleton_eq.symm hob
          · have hob := PredicateStep.lowerIntegerCollectionEqual_observation model ih ib hc
              leftInt right varsA varsR success
            exact PredicateStep.atomObs_of_eq (by rfl) hob
      · split at success
        · rename_i d'
          cases right with
          | integer rightInt =>
            have varsD : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) d' :=
              varsR.step fun _ _ h => h
            have hob := PredicateStep.lowerIntegerCollectionEqual_observation model ih ib hc
              rightInt left varsD varsL success
            exact PredicateStep.atomObs_of_eq PredicateStep.lift₂_eq_comm hob
        · exact PredicateStep.equalCollections_observation ih hc left right varsL varsR success
  | subset a d =>
    cases bound with
    | subset left right =>
      change (do let x ← next.collection c a; let y ← next.collection c d; pure ((x.pair y).predicate fun pair => .subset pair.1 pair.2)) = .ok result at success
      cases hx : next.collection c a with
      | error error => rw [hx] at success; contradiction
      | ok x =>
        cases hy : next.collection c d with
        | error error => rw [hx, hy] at success; contradiction
        | ok y =>
          rw [hx, hy] at success
          have same := Except.ok.inj success
          subst result
          have ha := ih.collection hc a x _ left (vars.step fun _ _ h => by
            simp only [LetAnalysis.varUsedPredicate, Bool.or_eq_false_iff] at h; exact h.1) hx
          have hd := ih.collection hc d y _ right (vars.step fun _ _ h => by
            simp only [LetAnalysis.varUsedPredicate, Bool.or_eq_false_iff] at h; exact h.2) hy
          apply FormulaObservation.predicate _ (x.pair y) (fun pair => .subset pair.1 pair.2)
            (Value.pair_built x y ha.built hd.built) (fun _ => .subset _ _)
          · rintro ⟨r, u⟩ pair
            obtain ⟨hr, hu⟩ := (Value.pair_meaning x y ha.built hd.built).mp pair
            obtain ⟨S, hS, _, rS⟩ := ha.sound r hr
            obtain ⟨T, hT, _, uT⟩ := hd.sound u hu
            refine ⟨S ⊆ T, ?_, ?_⟩
            · change Clafer.Constraints.lift₂ (· ⊆ ·)
                (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers a ρ t)
                (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers d ρ t) = some _
              simp [Clafer.Constraints.lift₂, hS, hT]
            · exact Mixed.unary_subset (completionAtom labels).injective rS uT
          · intro P hP
            change Clafer.Constraints.lift₂ (· ⊆ ·)
              (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers a ρ t)
              (SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers d ρ t) = some P at hP
            cases hS : SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers a ρ t with
            | none => simp [hS, Clafer.Constraints.lift₂] at hP
            | some S =>
              cases hT : SemanticsBridge.Behavioral.Expression.collection (Sets.model v) σ completeIntegers d ρ t with
              | none => simp [hT, Clafer.Constraints.lift₂] at hP
              | some T =>
                obtain ⟨r, hr⟩ := ha.complete S hS
                obtain ⟨u, hu⟩ := hd.complete T hT
                exact ⟨(r, u), (Value.pair_meaning x y ha.built hd.built).mpr ⟨hr, hu⟩⟩
  | integerEqual a d =>
    cases bound with
    | integerEqual left right =>
      have varsL : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) a :=
        vars.step fun _ _ h => by simp only [LetAnalysis.varUsedPredicate, Bool.or_eq_false_iff] at h; exact h.1
      have varsR : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) d :=
        vars.step fun _ _ h => by simp only [LetAnalysis.varUsedPredicate, Bool.or_eq_false_iff] at h; exact h.2
      have hob := PredicateStep.lowerIntegerCompare_observation model ih ib hc
        (cmp := .eq) (cmpSem := (· = ·))
        (fun i j => by simp [Backend.Alloy.Comparison.holds])
        left right varsL varsR success
      exact PredicateStep.atomObs_of_eq (by rfl) hob
  | less a d =>
    cases bound with
    | less left right =>
      have varsL : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) a :=
        vars.step fun _ _ h => by simp only [LetAnalysis.varUsedPredicate, Bool.or_eq_false_iff] at h; exact h.1
      have varsR : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) d :=
        vars.step fun _ _ h => by simp only [LetAnalysis.varUsedPredicate, Bool.or_eq_false_iff] at h; exact h.2
      have hob := PredicateStep.lowerIntegerCompare_observation model ih ib hc
        (cmp := .lt) (cmpSem := (· < ·))
        (fun i j => by simp [Backend.Alloy.Comparison.holds])
        left right varsL varsR success
      exact PredicateStep.atomObs_of_eq (by rfl) hob

end ClaferCompiler.Correctness.Behavioral.Full.Expressions
