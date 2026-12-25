module

public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsFoldStep

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full.Expressions
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full
open Backend.Alloy.Behavioral.Full.Expressions
open IR.Behavioral

namespace FilteredFoldStep
variable {v : IR.BehavioralStructural.Validated k} {b : Expression.Ranges.Inputs k}
  {s : Schema} {τ : Trace} {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)}
  {labels : Fin o ↪ Nat} {c : Context n} {ρ : Clafer.Behavioral.Environment (Completion o) n}
  {e : Environment} {t : Nat} {lets : LetEnv} {active : Fin n → Bool} {next : Pass k}

theorem guarded_meaning {w : Nat} (op : IR.BehavioralArithmetic.Fold)
    {cond : Backend.Alloy.Behavioral.Partial.Translation} {body : Value Integer}
    (hc : Partial.Built cond) (hb : Full.Value.Built body) (n : Integer) :
    Full.Value.Meaning s w τ e t (integerGuarded op cond body) n lets ↔
      (cond.defined.Holds s w τ e t lets ∧ ¬ cond.truth.positive.Holds s w τ e t lets ∧
        n = .literal (IntegerFold.initial op)) ∨
      (cond.defined.Holds s w τ e t lets ∧ cond.truth.positive.Holds s w τ e t lets ∧
        Full.Value.Meaning s w τ e t body n lets) := by
  unfold integerGuarded Full.Value.Meaning
  constructor
  · rintro ⟨g, member, holds⟩
    rcases List.mem_cons.mp member with eq | member
    · cases eq
      rw [Encoding.holds_and hc.defined (.unary .neg hc.truth.positive),
        Encoding.holds_neg hc.truth.positive] at holds
      exact Or.inl ⟨holds.1, holds.2, rfl⟩
    · have hguard : Full.Value.Meaning s w τ e t
          (Value.guard (.binary .conj cond.defined cond.truth.positive) body) n lets :=
        ⟨g, member, holds⟩
      rw [Full.Value.guard_meaning _ body (.binary .conj hc.defined hc.truth.positive) hb,
        Encoding.holds_and hc.defined hc.truth.positive] at hguard
      exact Or.inr ⟨hguard.1.1, hguard.1.2, hguard.2⟩
  · rintro (⟨hdef, hnpos, rfl⟩ | ⟨hdef, hpos, hm⟩)
    · refine ⟨.binary .conj cond.defined (.unary .neg cond.truth.positive),
        List.mem_cons_self, ?_⟩
      rw [Encoding.holds_and hc.defined (.unary .neg hc.truth.positive),
        Encoding.holds_neg hc.truth.positive]
      exact ⟨hdef, hnpos⟩
    · have hguard : Full.Value.Meaning s w τ e t
          (Value.guard (.binary .conj cond.defined cond.truth.positive) body) n lets :=
        (Full.Value.guard_meaning _ body (.binary .conj hc.defined hc.truth.positive) hb).mpr
          ⟨(Encoding.holds_and hc.defined hc.truth.positive).mpr ⟨hdef, hpos⟩, hm⟩
      obtain ⟨g, member, holds⟩ := hguard
      exact ⟨g, List.mem_cons_of_mem _ member, holds⟩

-- [proof->req~compiler-behavioral-partial-lowering~1]
/-- Guarded lowering preserves non-strict filtered terms: `cond` is required
strictly, while `body` is observed only when `cond` holds positively; otherwise
the neutral fold identity is emitted without inspecting `body`'s domain. -/
theorem guarded_observation {U : Type} {w : Nat}
    {σ : Clafer.Behavioral.Trace (Fin k) U} {ρ : Clafer.Behavioral.Environment U n} {x : U}
    {f : SemanticsBridge.Behavioral.Expression.Meaning U (n + 1)}
    {ct : Backend.Alloy.Behavioral.Partial.Translation}
    {val : Option Int} {bv : Value Integer}
    (op : IR.BehavioralArithmetic.Fold)
    (hc : FormulaObservation s w τ e t σ SemanticsBridge.Behavioral.Expression.observation
      (ρ.push {x}) f ct lets)
    (hb : IntegerObservation s w τ e t val bv lets)
    (fitId : Backend.Alloy.fitsInt w (IntegerFold.initial op) = true) :
    IntegerObservation s w τ e t
      (Clafer.Behavioral.FilteredAggregate.guardedTerm (SemanticsBridge.BehavioralArithmetic.fold op)
        (Clafer.Behavioral.FilteredAggregate.formulaObservation σ
          SemanticsBridge.Behavioral.Expression.observation f ρ t x) val)
      (integerGuarded op ct bv) lets := by
  classical
  have idEq : (SemanticsBridge.BehavioralArithmetic.fold op).identity = IntegerFold.initial op := by
    cases op <;> rfl
  refine ⟨SyntaxBuilt.integerGuarded op hc.built hb.built, ?_, ?_⟩
  · intro term hm
    rcases (guarded_meaning op hc.built hb.built term).mp hm with
      ⟨hdef, hnpos, rfl⟩ | ⟨hdef, hpos, hbody⟩
    · have hfdef : f.Defined σ SemanticsBridge.Behavioral.Expression.observation (ρ.push {x}) t :=
        hc.defined.mp hdef
      have hfnpos : ¬ f.denote σ SemanticsBridge.Behavioral.Expression.observation.canonical true
          (ρ.push {x}) t := fun h => hnpos ((hc.positive hfdef).mpr h)
      refine ⟨IntegerFold.initial op, ?_, .literal _, (Backend.Alloy.boundedInt_some_iff w _).mpr fitId⟩
      unfold Clafer.Behavioral.FilteredAggregate.formulaObservation
      simp only [ite_eq_left hfdef, Clafer.Behavioral.FilteredAggregate.guardedTerm_some_false _ hfnpos, idEq]
    · have hfdef : f.Defined σ SemanticsBridge.Behavioral.Expression.observation (ρ.push {x}) t :=
        hc.defined.mp hdef
      have hfpos : f.denote σ SemanticsBridge.Behavioral.Expression.observation.canonical true
          (ρ.push {x}) t := (hc.positive hfdef).mp hpos
      obtain ⟨z, hz, hterm, heval⟩ := hb.sound term hbody
      refine ⟨z, ?_, hterm, heval⟩
      unfold Clafer.Behavioral.FilteredAggregate.formulaObservation
      simp only [ite_eq_left hfdef, Clafer.Behavioral.FilteredAggregate.guardedTerm_some_true _ hfpos, hz]
  · intro z hz
    unfold Clafer.Behavioral.FilteredAggregate.formulaObservation at hz
    by_cases hfdef : f.Defined σ SemanticsBridge.Behavioral.Expression.observation (ρ.push {x}) t
    · simp only [ite_eq_left hfdef] at hz
      by_cases hfpos : f.denote σ SemanticsBridge.Behavioral.Expression.observation.canonical true
          (ρ.push {x}) t
      · rw [Clafer.Behavioral.FilteredAggregate.guardedTerm_some_true _ hfpos] at hz
        obtain ⟨term, hterm⟩ := hb.complete z hz
        exact ⟨term, (guarded_meaning op hc.built hb.built term).mpr
          (Or.inr ⟨hc.defined.mpr hfdef, (hc.positive hfdef).mpr hfpos, hterm⟩)⟩
      · exact ⟨.literal (IntegerFold.initial op), (guarded_meaning op hc.built hb.built _).mpr
          (Or.inl ⟨hc.defined.mpr hfdef, fun h => hfpos ((hc.positive hfdef).mp h), rfl⟩)⟩
    · simp only [ite_eq_right hfdef, Clafer.Behavioral.FilteredAggregate.guardedTerm_none] at hz
      cases hz

theorem fold_single_sourceValue {U : Type} {S : Set U} {xs : List U}
    (rep : xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ S)
    (op : IR.BehavioralArithmetic.Fold) (body : U → Option Int) :
    (SemanticsBridge.BehavioralArithmetic.fold op).eval S body =
      IntegerFold.sourceValue op (xs.map body) := by
  have hS : S = {x | x ∈ xs} := by
    ext x
    exact (rep.2 x).symm
  rw [hS, Occurrences.fold_list _ xs rep.1 body, Occurrences.sourceValue_list]
  by_cases h : ∀ x ∈ xs, (body x).isSome = true
  · simp only [ite_eq_left h]
    rfl
  · simp only [ite_eq_right h]

theorem list_length_of_rep {U : Type} {S : Set U} {xs : List U}
    (rep : xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ S) : xs.length = S.ncard := by
  classical
  have hS : S = (xs.toFinset : Set U) := by
    ext x
    simp [rep.2]
  rw [hS, Set.ncard_coe_finset, List.toFinset_card_of_nodup rep.1]

theorem selected_capture_sources
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    {estimate : Expression.Ranges.CollectionEstimate} {relation : Rel} {S : Set (Completion o)}
    (inside : S ⊆ observedDomain b.width)
    (bound : Ranges.CollectionBound completeIntegers estimate S)
    (rows : Mixed.Unary (completionAtom labels) S (relation.eval s b.width τ e t lets))
    (meaning : Full.Value.Meaning s b.width τ e t
      (FoldSelections.selected (c.captureAliases estimate.values) relation estimate.budget) heads lets) :
    ∃ xs, (xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ S) ∧
      List.Forall₂ (FoldSelections.HeadRows labels s b.width τ e lets) heads xs := by
  have selected := (FoldSelections.selected_meaning _ _ _).mp meaning |>.1
  have terms : ∀ entry ∈ c.captureAliases estimate.values, entry.Term :=
    fun r hr => (hc.aliases r (List.mem_filter.mp hr).1).term
  have cover : ∀ x ∈ S, ∃ entry ∈ c.captureAliases estimate.values,
      Mixed.Unary (completionAtom labels) {x} (entry.eval s b.width τ e t lets) := by
    intro x hx
    obtain ⟨entry, he, hs⟩ := captureAliases_cover hc inside bound x hx
    exact ⟨entry, he, hs t⟩
  obtain ⟨decode, singles, distinct, members⟩ := Selection.source_heads (Sum.inr 0)
    (completionAtom labels).injective rows terms cover bound.card selected
  refine ⟨heads.map decode, ⟨distinct, members⟩, ?_⟩
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro entry he
  refine ⟨(singles entry he).1, ?_⟩
  have stable := hc.aliases entry
    (List.mem_filter.mp (Selection.selections_members _ _ _ selected entry he)).1
  intro u row
  rw [← stable.rows t u row]
  exact (singles entry he).2 row

theorem selected_capture_complete
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    {estimate : Expression.Ranges.CollectionEstimate} {relation : Rel} {S : Set (Completion o)}
    (inside : S ⊆ observedDomain b.width)
    (bound : Ranges.CollectionBound completeIntegers estimate S)
    (rows : Mixed.Unary (completionAtom labels) S (relation.eval s b.width τ e t lets)) :
    ∃ heads, Full.Value.Meaning s b.width τ e t
      (FoldSelections.selected (c.captureAliases estimate.values) relation estimate.budget) heads lets := by
  have cover : ∀ row ∈ relation.eval s b.width τ e t lets,
      ∃ entry ∈ c.captureAliases estimate.values, (entry.eval s b.width τ e t lets).eraseDups = [row] := by
    intro row hr
    obtain ⟨x, hx, rfl⟩ := (rows row).mp hr
    obtain ⟨entry, he, hrows⟩ := captureAliases_cover hc inside bound x hx
    exact ⟨entry, he, Mixed.unary_singleton_rows (hrows t)⟩
  have cardBound : (relation.eval s b.width τ e t lets).toFinset.card ≤ estimate.budget := by
    rw [Mixed.unary_card (completionAtom labels).injective rows]
    exact bound.card
  obtain ⟨heads, hm, _, _, equal⟩ := Selection.selections_complete
    (c.captureAliases estimate.values) relation estimate.budget
    (fun r hr => (hc.aliases r (List.mem_filter.mp hr).1).term) cover cardBound
  exact ⟨heads, (FoldSelections.selected_meaning _ _ _).mpr ⟨hm, fun row => (equal row).symm⟩⟩

def memberStep (next : Pass k) (c : Context n) (estimate : Expression.Ranges.CollectionEstimate)
    (op : IR.BehavioralArithmetic.Fold) (filter : Expression.Formula k (n + 1))
    (body : Expression.Integer k (n + 1)) (entry : Rel) : Result (Value Integer) := do
  let elemCtx := c.push entry (Expression.Ranges.singleton estimate)
  let filt ← next.formula elemCtx filter
  let val ← next.integer elemCtx body
  return integerGuarded op filt val

def members (next : Pass k) (c : Context n) (estimate : Expression.Ranges.CollectionEstimate)
    (op : IR.BehavioralArithmetic.Fold) (filter : Expression.Formula k (n + 1))
    (body : Expression.Integer k (n + 1)) (entries : List Rel) : Result (Value Integer) := do
  let values ← entries.mapM (memberStep next c estimate op filter body)
  return integerFold op values

theorem memberStep_built (ib : SyntaxBuilt.PassBuilt next) (entry : Rel) :
    SyntaxBuilt.Success Full.Value.Built (memberStep next c estimate op filter body entry) :=
  SyntaxBuilt.bind (ib.formula (c.push entry (Expression.Ranges.singleton estimate)) filter)
    (fun _ hc =>
      SyntaxBuilt.bind (ib.integer (c.push entry (Expression.Ranges.singleton estimate)) body)
        (fun _ hv => SyntaxBuilt.pure (SyntaxBuilt.integerGuarded op hc hv)))

theorem members_built (ib : SyntaxBuilt.PassBuilt next) :
    SyntaxBuilt.Success Full.Value.Built (members next c estimate op filter body entries) :=
  SyntaxBuilt.bind (Q := Full.Value.Built) (f := fun values => pure (integerFold op values))
    (SyntaxBuilt.mapM _ entries (memberStep_built ib))
    (fun values hv => SyntaxBuilt.pure (SyntaxBuilt.integerFold op values hv))

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem members_observation (hm : ModelRows v b s τ σ labels)
    (ih : PassObservation v b s τ σ labels next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (filterBound : Expression.Ranges.FormulaBound b
      (Expression.Ranges.push c.estimates (Expression.Ranges.singleton estimate)) filter)
    (bodyBound : Expression.Ranges.IntegerBound b
      (Expression.Ranges.push c.estimates (Expression.Ranges.singleton estimate)) body range)
    (varsFilter : LetAnalysis.VarsOkFormula (Fin.cases true active)
      (Fin.cases true (fun i => c.varRigid[i])) filter)
    (varsBody : LetAnalysis.VarsOkInteger (Fin.cases true active)
      (Fin.cases true (fun i => c.varRigid[i])) body)
    (membersIn : ∀ x ∈ xs, x ∈ S) (inside : S ⊆ observedDomain b.width)
    (bounded : Ranges.CollectionBound completeIntegers estimate S)
    (rows : List.Forall₂ (FoldSelections.HeadRows labels s b.width τ e lets) entries xs)
    (size : xs.length ≤ estimate.budget)
    (fits : (Expression.Ranges.foldRange op estimate.budget
      (Expression.Ranges.guardedRange op range)).fits b.width = true)
    (success : members next c estimate op filter body entries = .ok result) :
    IntegerObservation s b.width τ e t
      (IntegerFold.sourceValue op (xs.map fun x =>
        Clafer.Behavioral.FilteredAggregate.guardedTerm (SemanticsBridge.BehavioralArithmetic.fold op)
          (Clafer.Behavioral.FilteredAggregate.formulaObservation σ
            SemanticsBridge.Behavioral.Expression.observation
            (SemanticsBridge.Behavioral.Expression.formula (Sets.model v) σ completeIntegers filter) ρ t x)
          (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers body (ρ.push {x}) t)))
      result lets := by
  have fitId : Backend.Alloy.fitsInt b.width (IntegerFold.initial op) = true := by
    simpa using IntegerFold.prefixes_fit op (Expression.Ranges.guardedRange op range) fits
      (zs := []) (by simp) (by simp) [] (by simp)
  cases run : entries.mapM (memberStep next c estimate op filter body) with
  | error err => simp [members, run, bind, Except.bind] at success
  | ok values =>
    have eq : integerFold op values = result := by
      simpa [members, run, bind, Except.bind, pure, Except.pure] using success
    subst result
    have paired := mapM_ok _ _ _ run
    let guardedFn : Completion o → Option Int := fun x =>
      Clafer.Behavioral.FilteredAggregate.guardedTerm (SemanticsBridge.BehavioralArithmetic.fold op)
        (Clafer.Behavioral.FilteredAggregate.formulaObservation σ
          SemanticsBridge.Behavioral.Expression.observation
          (SemanticsBridge.Behavioral.Expression.formula (Sets.model v) σ completeIntegers filter) ρ t x)
        (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers body (ρ.push {x}) t)
    have observations : List.Forall₂ (fun x val => IntegerObservation s b.width τ e t (guardedFn x) val lets)
        xs values := by
      clear success run size
      induction rows generalizing values with
      | nil => cases paired; exact .nil
      | @cons entry x entries xs row rest rec =>
        cases paired with
        | @cons _ valEntry _ _ compiled tail =>
          have capture := hc.push entry _ {x} row.1 row.2
            (by intro y hy; exact (Set.mem_singleton_iff.mp hy).symm ▸ inside (membersIn x (by simp)))
            (bounded.singleton_member (membersIn x (by simp)))
          have hvarsF : LetAnalysis.VarsOkFormula (Fin.cases true active)
              (fun i => (c.push entry (Expression.Ranges.singleton estimate)).varRigid[i]) filter := by
            simpa only [Context.push, LexicalRows.pushBool_fun] using varsFilter
          have hvarsB : LetAnalysis.VarsOkInteger (Fin.cases true active)
              (fun i => (c.push entry (Expression.Ranges.singleton estimate)).varRigid[i]) body := by
            simpa only [Context.push, LexicalRows.pushBool_fun] using varsBody
          cases hcf : next.formula (c.push entry (Expression.Ranges.singleton estimate)) filter with
          | error err => simp [memberStep, hcf, bind, Except.bind] at compiled
          | ok cond =>
            cases hcb : next.integer (c.push entry (Expression.Ranges.singleton estimate)) body with
            | error err => simp [memberStep, hcf, hcb, bind, Except.bind] at compiled
            | ok val =>
              have hge : integerGuarded op cond val = valEntry := by
                simpa [memberStep, hcf, hcb, bind, Except.bind, pure, Except.pure] using compiled
              rw [← hge]
              exact .cons
                (guarded_observation op
                  (ih.formula capture filter cond filterBound hvarsF hcf)
                  (ih.integer capture body val range bodyBound hvarsB hcb) fitId)
                (rec (fun y hy => membersIn y (by simp [hy])) _ tail)
    have observations' : List.Forall₂ (fun src val => IntegerObservation s b.width τ e t src val lets)
        (xs.map guardedFn) values := by
      simpa [List.forall₂_map_left_iff] using observations
    apply IntegerFold.observation op observations' (Expression.Ranges.guardedRange op range)
      estimate.budget (by simpa using size) ?_ fits
    intro source member z value
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    classical
    unfold guardedFn Clafer.Behavioral.FilteredAggregate.guardedTerm at value
    cases hp : Clafer.Behavioral.FilteredAggregate.formulaObservation σ
        SemanticsBridge.Behavioral.Expression.observation
        (SemanticsBridge.Behavioral.Expression.formula (Sets.model v) σ completeIntegers filter) ρ t x with
    | none => simp [hp] at value
    | some P =>
      simp only [hp] at value
      by_cases hP : P
      · simp only [ite_eq_left hP] at value
        exact Ranges.guardedRange_contains_value op
          (Ranges.integer_bound hm.ranges (hc.ranges.push (bounded.singleton_member (membersIn x hx)))
            bodyBound value)
      · simp only [ite_eq_right hP, Option.some.injEq] at value
        subst value
        exact Ranges.guardedRange_contains_identity op range

def relationBranch (next : Pass k) (c : Context n) (estimate : Expression.Ranges.CollectionEstimate)
    (op : IR.BehavioralArithmetic.Fold) (filter : Expression.Formula k (n + 1))
    (body : Expression.Integer k (n + 1)) (relation : Rel) : Result (Value Integer) :=
  valueMapM (FoldSelections.selected (c.captureAliases estimate.values) relation estimate.budget)
    (members next c estimate op filter body)

theorem relationBranch_built (ib : SyntaxBuilt.PassBuilt next) {rel : Rel} :
    SyntaxBuilt.Success Full.Value.Built
      (relationBranch next c estimate op filter body rel) :=
  SyntaxBuilt.valueMapM _ _ (FoldSelections.selected_built _ _ _)
    (fun _ => members_built ib)

theorem collection_map {U : Type} {w : Nat} {atom : U → Atom}
    {source : Option (Set U)} {g : Set U → Option Int}
    (a : Value Rel) (f : Rel → Result (Value Integer))
    (ha : CollectionObservation s w τ e t atom source a lets)
    (bodies : ∀ r result, f r = .ok result → Full.Value.Built result)
    (observe : ∀ r S result, source = some S →
      r.Term → Mixed.Unary atom S (r.eval s w τ e t lets) →
      f r = .ok result → IntegerObservation s w τ e t (g S) result lets)
    (success : valueMapM a f = .ok result) :
    IntegerObservation s w τ e t (source.bind g) result lets := by
  refine ⟨SyntaxBuilt.valueMapM a f ha.built bodies _ success, ?_, ?_⟩
  · intro term ht
    obtain ⟨r, value, hr, compiled, meaning⟩ := (valueMapM_meaning a f ha.built bodies success).mp ht
    obtain ⟨S, sourceEq, hterm, hrows⟩ := ha.sound r hr
    obtain ⟨z, hz, termBuilt, eval⟩ := (observe r S value sourceEq hterm hrows compiled).sound term meaning
    exact ⟨z, by simp [sourceEq, hz], termBuilt, eval⟩
  · intro z hz
    obtain ⟨S, sourceEq, hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨r, hr⟩ := ha.complete S sourceEq
    obtain ⟨actual, actualEq, hterm, hrows⟩ := ha.sound r hr
    have eq := Option.some.inj (actualEq.symm.trans sourceEq)
    subst actual
    obtain ⟨guard, member, holds⟩ := hr
    obtain ⟨value, compiled⟩ := (valueMapM_expansion a f success).2 guard r member
    obtain ⟨term, meaning⟩ := (observe r S value sourceEq hterm hrows compiled).complete z hz
    exact ⟨term, (valueMapM_meaning a f ha.built bodies success).mpr
      ⟨r, value, ⟨guard, member, holds⟩, compiled, meaning⟩⟩

end FilteredFoldStep

variable {v : IR.BehavioralStructural.Validated k} {b : Expression.Ranges.Inputs k}
  {s : Schema} {τ : Trace} {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)}
  {labels : Fin o ↪ Nat} {c : Context n} {ρ : Clafer.Behavioral.Environment (Completion o) n}
  {e : Environment} {t : Nat} {lets : LetEnv} {active : Fin n → Bool} {next : Pass k} {fuel : Nat}

-- [proof->req~compiler-behavioral-partial-lowering~1]
-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Filtered comprehension aggregate lowering preserves strict domain/filter
definedness, non-strict body definedness on filtered-out elements, neutral
identities (`0`/`1`), and checked prefix ranges via `foldFiltered_eq_guarded_sum`. -/
theorem filteredFoldStep (hm : ModelRows v b s τ σ labels)
    (ih : PassObservation v b s τ σ labels next) (ib : SyntaxBuilt.PassBuilt next)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (bound : Expression.Ranges.IntegerBound b c.estimates (.filteredFold op domain filter body) range)
    (vars : LetAnalysis.VarsOkInteger active (fun i => c.varRigid[i]) (.filteredFold op domain filter body))
    (success : (lowerStep v b fuel next).integer c (.filteredFold op domain filter body) = .ok result) :
    IntegerObservation s b.width τ e t
      (SemanticsBridge.Behavioral.Expression.integer (Sets.model v) σ completeIntegers
        (.filteredFold op domain filter body) ρ t) result lets := by
  have varsDom : LetAnalysis.VarsOkCollection active (fun i => c.varRigid[i]) domain :=
    vars.step fun _ _ h => by
      simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.1
  have varsFilter : LetAnalysis.VarsOkFormula (Fin.cases true active)
      (Fin.cases true (fun i => c.varRigid[i])) filter :=
    vars.push_rigid fun _ _ h => by
      simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.1.2
  have varsBody : LetAnalysis.VarsOkInteger (Fin.cases true active)
      (Fin.cases true (fun i => c.varRigid[i])) body :=
    vars.push_rigid fun _ _ h => by
      simp only [LetAnalysis.varUsedInteger, Bool.or_eq_false_iff] at h; exact h.2
  cases bound with
  | filteredFold domBound filterBound bodyBound fits =>
    rename_i domEst bodyRange
    cases hr : collectionEstimate b fuel c domain with
    | error err => simp [lowerStep, hr, bind, Except.bind] at success
    | ok estimate =>
      have checked := collectionEstimate_certificate hr
      have same := Expression.Ranges.collection_unique domBound checked
      subst domEst
      cases compiled : next.collection c domain with
      | error err => simp [lowerStep, hr, compiled, bind, Except.bind] at success
      | ok domainValue =>
        have run : valueMapM domainValue
            (FilteredFoldStep.relationBranch next c estimate op filter body) = .ok result := by
          unfold FilteredFoldStep.relationBranch FilteredFoldStep.members FilteredFoldStep.memberStep FoldSelections.selected
          simpa [lowerStep, hr, compiled, bind, Except.bind, pure, Except.pure] using success
        rw [SemanticsBridge.Behavioral.Expression.integer_filteredFold_eq_guarded]
        apply FilteredFoldStep.collection_map _ _
          (ih.collection hc domain domainValue _ checked varsDom compiled)
          (fun _ => FilteredFoldStep.relationBranch_built ib) ?_ run
        intro relation S value source _ hrows branch
        have inside := collection_inside hm hc checked source
        have semBound := Ranges.collection_bound hm.ranges hc.ranges checked source
        apply FoldStep.sameSource_map _ _ (FoldSelections.selected_built _ _ _)
          (fun _ => FilteredFoldStep.members_built ib) ?_
          (FilteredFoldStep.selected_capture_complete hc inside semBound hrows) branch
        intro entries branchResult selected compiledMembers
        obtain ⟨xs, rep, headRows⟩ :=
          FilteredFoldStep.selected_capture_sources hc inside semBound hrows selected
        rw [FilteredFoldStep.fold_single_sourceValue rep op]
        have size : xs.length ≤ estimate.budget := by
          rw [FilteredFoldStep.list_length_of_rep rep]
          exact semBound.card
        exact FilteredFoldStep.members_observation hm ih hc filterBound bodyBound
          varsFilter varsBody (fun x hx => (rep.2 x).mp hx) inside semBound headRows
          size fits compiledMembers

end ClaferCompiler.Correctness.Behavioral.Full.Expressions
