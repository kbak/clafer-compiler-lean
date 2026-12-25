module

public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsFoldSelections
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsRangeBridge

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full.Expressions
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral
open IR.Behavioral
namespace FoldSelections

theorem estimates_fit {b : Expression.Ranges.Inputs k} {Γ : Expression.Ranges.Context n}
    {ds : Expression.Collections k n} {estimates : List Expression.Ranges.CollectionEstimate}
    (bound : Expression.Ranges.CollectionsBound b Γ ds estimates) :
    ∀ estimate ∈ estimates, estimate.values.fits b.width = true := by
  induction estimates generalizing ds with
  | nil => simp
  | cons estimate estimates ih =>
    cases bound with
    | cons head tail =>
      intro value hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Expression.Ranges.collection_fits head
      · exact ih tail value hv

variable {v : IR.BehavioralStructural.Validated k} {b : Expression.Ranges.Inputs k}
  {s : Schema} {τ : Trace} {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)}
  {labels : Fin o ↪ Nat} {c : Backend.Alloy.Behavioral.Full.Expressions.Context n}
  {ρ : Clafer.Behavioral.Environment (Completion o) n} {e : Environment} {t : Nat}
  {lets : LetEnv} {active : Fin n → Bool}

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem domains (hm : ModelRows v b s τ σ labels)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (cert : Expression.Ranges.CollectionsBound b c.estimates ds estimates)
    (value : SemanticsBridge.Behavioral.Expression.collections (Sets.model v) σ completeIntegers ds ρ t = some sets)
    (represented : List.Forall₂ (fun (r : Rel) S => r.Term ∧
      Mixed.Unary (completionAtom labels) S (r.eval s b.width τ e t lets)) relations sets) :
    List.Forall₂ (DomainRows labels s b.width τ e t lets) (relations.zip estimates) sets := by
  have semantic := Ranges.collections_bound hm.ranges hc.ranges cert value
  have fits := estimates_fit cert
  clear cert value
  induction represented generalizing estimates with
  | nil => cases semantic; exact .nil
  | @cons r S rs sets head tail ih =>
    cases semantic with
    | cons hs rest =>
      refine .cons ⟨head.2, hs.card, ?_⟩ (ih rest (fun r hr => fits r (List.mem_cons_of_mem _ hr)))
      intro x hx
      cases x with
      | inl x => trivial
      | inr z =>
        exact interval_fits_value _ (fits _ List.mem_cons_self) (hs.values _ hx ⟨z, rfl⟩)

theorem domains_inside (represented : List.Forall₂ (DomainRows labels s w τ e t lets) pairs sets) :
    Ranges.unionSets sets ⊆ observedDomain w := by
  have allInside : ∀ S ∈ sets, S ⊆ observedDomain w := by
    induction represented with
    | nil => simp
    | cons h _ ih =>
      intro S hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h.2.2
      · exact ih S hs
  intro x hx
  obtain ⟨S, hs, hx⟩ := hx
  exact allInside S hs hx

def foldChoices (k : Nat) (c : Backend.Alloy.Behavioral.Full.Expressions.Context n)
    (pairs : List (Rel × Expression.Ranges.CollectionEstimate))
    (initial : Full.Value (List Rel) := .pure []) : Full.Value (List Rel) :=
  pairs.foldl (fun before pair => (before.pair (Backend.Alloy.Behavioral.Full.Expressions.foldSelect k c pair.1 pair.2)).map
    fun (old, now) => old ++ now) initial

theorem foldChoices_built (k : Nat) (c : Backend.Alloy.Behavioral.Full.Expressions.Context n)
    (pairs : List (Rel × Expression.Ranges.CollectionEstimate))
    (hi : Full.Value.Built initial) : Full.Value.Built (foldChoices k c pairs initial) :=
  SyntaxBuilt.foldOccurrenceChoices k c pairs initial hi

theorem foldChoices_meaning (k : Nat) (c : Backend.Alloy.Behavioral.Full.Expressions.Context n)
    (pairs : List (Rel × Expression.Ranges.CollectionEstimate))
    (hi : Full.Value.Built initial) :
    Full.Value.Meaning s w τ e t (foldChoices k c pairs initial) heads lets ↔
      ∃ start groups, Full.Value.Meaning s w τ e t initial start lets ∧
        List.Forall₂ (fun pair group =>
          Full.Value.Meaning s w τ e t (Backend.Alloy.Behavioral.Full.Expressions.foldSelect k c pair.1 pair.2) group lets) pairs groups ∧
        heads = start ++ groups.flatten := by
  induction pairs generalizing initial with
  | nil => simp [foldChoices, List.forall₂_nil_left_iff]
  | cons pair pairs ih =>
    change Full.Value.Meaning s w τ e t
      (foldChoices k c pairs ((initial.pair (Backend.Alloy.Behavioral.Full.Expressions.foldSelect k c pair.1 pair.2)).map
        fun (old, now) => old ++ now)) heads lets ↔ _
    rw [ih (Full.Value.map_built _ _ (Full.Value.pair_built _ _ hi (SyntaxBuilt.foldSelect_built k c pair.1 pair.2)))]
    constructor
    · rintro ⟨start, groups, hm, hs, rfl⟩
      obtain ⟨⟨old, now⟩, pairMeaning, rfl⟩ := (Full.Value.map_meaning _ _).mp hm
      obtain ⟨ho, hn⟩ := (Full.Value.pair_meaning _ _ hi (SyntaxBuilt.foldSelect_built k c pair.1 pair.2)).mp pairMeaning
      exact ⟨old, now :: groups, ho, .cons hn hs, by simp [List.append_assoc]⟩
    · rintro ⟨start, groups, hs, hg, rfl⟩
      cases hg with
      | cons hnow hrest =>
        refine ⟨_, _, (Full.Value.map_meaning _ _).mpr
          ⟨(start, _), (Full.Value.pair_meaning _ _ hi (SyntaxBuilt.foldSelect_built k c pair.1 pair.2)).mpr ⟨hs, hnow⟩, rfl⟩,
          hrest, ?_⟩
        simp [List.append_assoc]

theorem foldChoices_initial_meaning (k : Nat) (c : Backend.Alloy.Behavioral.Full.Expressions.Context n)
    (pairs : List (Rel × Expression.Ranges.CollectionEstimate)) :
    Full.Value.Meaning s w τ e t (foldChoices k c pairs) heads lets ↔
      ∃ groups, List.Forall₂ (fun pair group =>
          Full.Value.Meaning s w τ e t (Backend.Alloy.Behavioral.Full.Expressions.foldSelect k c pair.1 pair.2) group lets) pairs groups ∧
        heads = groups.flatten := by
  rw [foldChoices_meaning k c pairs (Full.Value.pure_built _)]
  simp only [Full.Value.pure_meaning]
  simp

theorem foldSelect_sources (hm : ModelRows v b s τ σ labels)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (hterm : pair.1.Term)
    (rows : DomainRows labels s b.width τ e t lets pair S)
    (bound : Ranges.CollectionBound completeIntegers pair.2 S)
    (meaning : Full.Value.Meaning s b.width τ e t
      (Backend.Alloy.Behavioral.Full.Expressions.foldSelect k c pair.1 pair.2) heads lets) :
    ∃ xs, (xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ S) ∧
      List.Forall₂ (HeadRows labels s b.width τ e lets) heads xs := by
  unfold Backend.Alloy.Behavioral.Full.Expressions.foldSelect at meaning
  split at meaning
  · rename_i hfast
    simp only [Bool.and_eq_true, beq_iff_eq] at hfast
    obtain ⟨⟨hbud, hmin⟩, hrigid⟩ := hfast
    obtain ⟨x, rfl⟩ := bound.singleton_exact hmin hbud
    have eq : heads = [pair.1] := (Full.Value.pure_meaning _ _).mp meaning
    subst eq
    have hstable := LetAnalysis.isRigid_sound (s := s) (w := b.width) (e := e)
      hm.staticSigs hm.staticParent hc.context.letRigid_ok hterm hrigid
    refine ⟨[x], ⟨List.nodup_singleton x, by simp⟩, .cons ⟨hterm, ?_⟩ .nil⟩
    intro u row
    rw [hstable.rows u t row]
    exact rows.1 row
  · have selected := (selected_meaning _ _ _).mp meaning |>.1
    have terms : ∀ entry ∈ c.captureAliases pair.2.values, entry.Term :=
      fun r hr => (hc.aliases r (List.mem_filter.mp hr).1).term
    have cover : ∀ x ∈ S, ∃ entry ∈ c.captureAliases pair.2.values,
        Mixed.Unary (completionAtom labels) {x} (entry.eval s b.width τ e t lets) := by
      intro x hx
      obtain ⟨entry, he, hs⟩ := captureAliases_cover hc rows.2.2 bound x hx
      exact ⟨entry, he, hs t⟩
    obtain ⟨decode, singles, distinct, members⟩ := Selection.source_heads (Sum.inr 0)
      (completionAtom labels).injective rows.1 terms cover rows.2.1 selected
    refine ⟨heads.map decode, ⟨distinct, members⟩, ?_⟩
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro entry he
    refine ⟨(singles entry he).1, ?_⟩
    have mem := List.mem_filter.mp (Selection.selections_members _ _ _ selected entry he)
    have stable := hc.aliases entry mem.1
    intro u row
    rw [← stable.rows t u row]
    exact (singles entry he).2 row

theorem foldSelect_complete (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (rows : DomainRows labels s b.width τ e t lets pair S)
    (bound : Ranges.CollectionBound completeIntegers pair.2 S) :
    ∃ heads, Full.Value.Meaning s b.width τ e t
      (Backend.Alloy.Behavioral.Full.Expressions.foldSelect k c pair.1 pair.2) heads lets := by
  unfold Backend.Alloy.Behavioral.Full.Expressions.foldSelect
  split
  · exact ⟨[pair.1], (Full.Value.pure_meaning _ _).mpr rfl⟩
  · have cover : ∀ row ∈ pair.1.eval s b.width τ e t lets,
        ∃ entry ∈ c.captureAliases pair.2.values, (entry.eval s b.width τ e t lets).eraseDups = [row] := by
      intro row hr
      obtain ⟨x, hx, rfl⟩ := (rows.1 row).mp hr
      obtain ⟨entry, he, hrows⟩ := captureAliases_cover hc rows.2.2 bound x hx
      exact ⟨entry, he, Mixed.unary_singleton_rows (hrows t)⟩
    have cardBound : (pair.1.eval s b.width τ e t lets).toFinset.card ≤ pair.2.budget := by
      rw [Mixed.unary_card (completionAtom labels).injective rows.1]
      exact rows.2.1
    obtain ⟨heads, hm, _, _, equal⟩ := Selection.selections_complete (c.captureAliases pair.2.values)
      pair.1 pair.2.budget (fun r hr => (hc.aliases r (List.mem_filter.mp hr).1).term) cover cardBound
    exact ⟨heads, (selected_meaning _ _ _).mpr ⟨hm, fun row => (equal row).symm⟩⟩

theorem foldChoices_sources (hm : ModelRows v b s τ σ labels)
    (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (terms : ∀ pair ∈ pairs, pair.1.Term)
    (rows : List.Forall₂ (DomainRows labels s b.width τ e t lets) pairs sets)
    (bounds : List.Forall₂ (fun pair S => Ranges.CollectionBound completeIntegers pair.2 S) pairs sets)
    (meaning : Full.Value.Meaning s b.width τ e t (foldChoices k c pairs) heads lets) :
    ∃ lists, List.Forall₂ (fun S xs => xs.Nodup ∧ ∀ x, x ∈ xs ↔ x ∈ S) sets lists ∧
      List.Forall₂ (HeadRows labels s b.width τ e lets) heads lists.flatten := by
  obtain ⟨groups, hgroups, rfl⟩ := (foldChoices_initial_meaning k c pairs).mp meaning
  clear meaning
  induction rows generalizing groups with
  | nil => cases hgroups; exact ⟨[], .nil, .nil⟩
  | cons row rows ih =>
    cases hgroups with
    | cons hnow hrest =>
      cases bounds with
      | cons hb hbrest =>
        obtain ⟨xs, hx, hrep⟩ := foldSelect_sources hm hc (terms _ List.mem_cons_self) row hb hnow
        obtain ⟨lists, hl, hrels⟩ := ih (fun p hp => terms p (List.mem_cons_of_mem _ hp)) hbrest _ hrest
        exact ⟨xs :: lists, .cons hx hl, forall₂_append hrep hrels⟩

theorem foldChoices_complete (hc : LexicalRows v b s τ σ labels c ρ e t lets active)
    (rows : List.Forall₂ (DomainRows labels s b.width τ e t lets) pairs sets)
    (bounds : List.Forall₂ (fun pair S => Ranges.CollectionBound completeIntegers pair.2 S) pairs sets) :
    ∃ heads, Full.Value.Meaning s b.width τ e t (foldChoices k c pairs) heads lets := by
  have groups : ∃ groups, List.Forall₂ (fun pair group =>
      Full.Value.Meaning s b.width τ e t
        (Backend.Alloy.Behavioral.Full.Expressions.foldSelect k c pair.1 pair.2) group lets) pairs groups := by
    induction rows with
    | nil => exact ⟨[], .nil⟩
    | cons row rows ih =>
      cases bounds with
      | cons hb hbrest =>
        obtain ⟨head, hh⟩ := foldSelect_complete hc row hb
        obtain ⟨rest, hr⟩ := ih hbrest
        exact ⟨head :: rest, .cons hh hr⟩
  obtain ⟨groups, hgroups⟩ := groups
  exact ⟨groups.flatten, (foldChoices_initial_meaning k c pairs).mpr ⟨groups, hgroups, rfl⟩⟩

end FoldSelections
end ClaferCompiler.Correctness.Behavioral.Full.Expressions
