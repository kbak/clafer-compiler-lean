module

public import ClaferCompiler.Correctness.Behavioral.Full.RangesValues
public import Clafer.Behavioral.FilteredAggregate
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Card

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full.Ranges
open IR.Behavioral.Expression.Ranges
open IR.Expr IR.BehavioralArithmetic
open scoped BigOperators

universe u
variable {U : Type u}

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- The fold budget counts indexed occurrences, including equal values and
repeated operands. Every finite prefix is bounded by the same conservative range. -/
theorem fold_range (op : Fold) {S : Set U} (finite : S.Finite)
    (count : S.ncard ≤ budget) (value : U → Option Int)
    (bounded : ∀ x ∈ S, ∀ z, value x = some z → r.Contains z)
    (result : (SemanticsBridge.BehavioralArithmetic.fold op).eval S value = some z) :
    (foldRange op budget r).Contains z := by
  classical
  have defined := ((Clafer.Behavioral.Aggregate.fold_defined_iff
    (SemanticsBridge.BehavioralArithmetic.fold op) S value).mp ⟨z, result⟩).2
  rw [Clafer.Behavioral.Aggregate.fold_finite _ finite value defined] at result
  let values := finite.toFinset.toList.map (fun x => (value x).getD 0)
  have size : values.length ≤ budget := by
    simpa only [values, List.length_map, Finset.length_toList,
      ← Set.ncard_eq_toFinset_card S finite] using count
  have members : ∀ x ∈ values, r.Contains x := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    have hx : x ∈ S := by simpa using hx
    have hxdef := defined x hx
    cases hval : value x with
    | none => simp [hval] at hxdef
    | some z => simpa [hval] using bounded x hx z hval
  cases op with
  | sum =>
    have eq : z = values.sum := by
      simpa [SemanticsBridge.BehavioralArithmetic.fold, values] using (Option.some.inj result).symm
    rw [eq]
    exact SemanticsBridge.BehavioralArithmetic.fold_sum_range size members
  | product =>
    have eq : z = values.prod := by
      simpa [SemanticsBridge.BehavioralArithmetic.fold, values] using (Option.some.inj result).symm
    rw [eq]
    exact SemanticsBridge.BehavioralArithmetic.fold_product_range size members

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem guardedRange_contains_value (op : Fold) {r : Interval} {z : Int} (h : r.Contains z) :
    (guardedRange op r).Contains z :=
  ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem guardedRange_contains_identity (op : Fold) (r : Interval) :
    (guardedRange op r).Contains (SemanticsBridge.BehavioralArithmetic.fold op).identity := by
  cases op with
  | sum =>
    exact ⟨(min_le_right _ _).trans (le_refl 0), (le_refl 0).trans (le_max_right _ _)⟩
  | product =>
    exact ⟨(min_le_right _ _).trans (le_refl 1), (le_refl 1).trans (le_max_right _ _)⟩

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Filtered comprehension fold bounds include the neutral identity (`0`/`1`) on
filtered-out elements via `guardedRange`, reusing `foldFiltered_eq_guarded_sum`. -/
theorem filteredFold_range (op : Fold) {S : Set U} (finite : S.Finite)
    (count : S.ncard ≤ budget) (pred : U → Option Prop) (value : U → Option Int)
    (bounded : ∀ x ∈ S, ∀ z, value x = some z → r.Contains z)
    (result : (SemanticsBridge.BehavioralArithmetic.fold op).evalFiltered S pred value = some z) :
    (foldRange op budget (guardedRange op r)).Contains z := by
  classical
  rw [Clafer.Behavioral.FilteredAggregate.foldFiltered_eq_guarded_sum] at result
  apply fold_range op finite count _ ?_ result
  intro x hx w hw
  unfold Clafer.Behavioral.FilteredAggregate.guardedTerm at hw
  cases hp : pred x with
  | none => simp [hp] at hw
  | some P =>
    simp only [hp] at hw
    by_cases hP : P
    · simp only [ite_eq_left hP] at hw
      exact guardedRange_contains_value op (bounded x hx w hw)
    · simp only [ite_eq_right hP, Option.some.injEq] at hw
      subst hw
      exact guardedRange_contains_identity op r

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem occurrences_card (domains : List (Set U))
    (finite : ∀ i : Fin domains.length, domains[i].Finite) :
    (Clafer.Behavioral.PrimitiveExpression.occurrences domains).ncard =
      ∑ i : Fin domains.length, (domains[i]).ncard := by
  classical
  let : ∀ i : Fin domains.length, Fintype (domains[i]) := fun i => (finite i).fintype
  let eq : (Clafer.Behavioral.PrimitiveExpression.occurrences domains) ≃
      (Σ i : Fin domains.length, domains[i]) :=
    Equiv.subtypeProdEquivSigmaSubtype fun (i : Fin domains.length) (x : U) => x ∈ domains[i]
  rw [← Nat.card_coe_set_eq, Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun i _ => Set.fintypeCard_eq_ncard (domains[i]))

end ClaferCompiler.Correctness.Behavioral.Full.Ranges
