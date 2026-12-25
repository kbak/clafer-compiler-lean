module

public import ClaferCompiler.SemanticsBridge.Behavioral.Expression
public import ClaferCompiler.Frontend.Behavioral.ExpressionRules

@[expose] public noncomputable section
namespace ClaferCompiler.Tests.BehavioralExpression
open IR.Behavioral
open SemanticsBridge.Behavioral.Expression
open Clafer.Behavioral (Environment Trace)

variable (m : Clafer.Semantics.EffectiveCore k) (τ : Trace (Fin k) U)
  (R : Clafer.Constraints.IntegerRealization U) (ρ : Environment U n) (t : Nat)

-- [utest->req~compiler-behavioral-elaboration~1]
/-- The unselected zero is defined, and does not become an extra divisor. -/
theorem selected_denominator :
    integer m τ R (.binary .divide (.literal 1) (.ite .truth (.literal 1) (.literal 0))) ρ t = some 1 := by
  change Clafer.Behavioral.Arithmetic.Binary.divide.eval (some 1)
    (IR.BehavioralArithmetic.conditional (condition τ .truth ρ t) (some 1) (some 0)) = some 1
  rw [condition_truth]
  rfl

-- [utest->req~compiler-behavioral-elaboration~1]
theorem undefined_unselected_branch :
    integer m τ R (.ite .truth (.literal 1) (.binary .divide (.literal 1) (.literal 0))) ρ t = none := by
  classical
  simp [integer, choose, condition, IR.BehavioralArithmetic.conditional,
    Clafer.Behavioral.Formula.Defined, Clafer.Behavioral.Formula.raw,
    SemanticsBridge.BehavioralArithmetic.binary, Clafer.Behavioral.Arithmetic.Binary.eval,
    Clafer.Behavioral.Arithmetic.Binary.apply]

-- [utest->req~compiler-behavioral-elaboration~1]
theorem partial_navigation (s : Step k) :
    collection m τ R (.step s (.integer (.binary .divide (.literal 1) (.literal 0)))) ρ t = none := by
  simp [collection, SemanticsBridge.BehavioralArithmetic.binary,
    Clafer.Behavioral.Arithmetic.Binary.eval, Clafer.Behavioral.Arithmetic.Binary.apply]

open Frontend Frontend.Behavioral Frontend.Behavioral.Values in
-- [utest->req~compiler-behavioral-elaboration~1]
/-- Tail-name existence and uniqueness are deliberately absent from the rule. -/
theorem literal_empty_navigation (v : IR.BehavioralStructural.Validated k) (owner : Fin k)
    (Γ : Context k n) (root op tail : Token) (span : SourceSpan)
    (hr : root.text = "noclafer") (hd : op.text = ".")
    (ht : Resolution.integerName tail.text = false) :
    Expressions.Elaborates v owner Γ none (.binary op (.name root) (.name tail) span)
      (.collection .empty (.set .empty)) :=
  .emptyNavigation (.dot hd (.literal hr) (.name ht)) .empty

open Frontend Frontend.Behavioral Frontend.Behavioral.Values in
-- [utest->req~compiler-behavioral-elaboration~1]
theorem relative_empty_navigation (v : IR.BehavioralStructural.Validated k) (owner : Fin k)
    (Γ : Context k n) (root op tail : Token) (span : SourceSpan) (type : Values.Ty k)
    (a : Expression.Collection k n) (hr : root.text = "noclafer") (hd : op.text = ".")
    (ht : Resolution.integerName tail.text = false) :
    Expressions.Elaborates v owner Γ (some (.collection type a))
      (.binary op (.name root) (.name tail) span) (.collection .empty (.inter a (.set .empty))) :=
  .emptyNavigation (.dot hd (.literal hr) (.name ht)) .emptyRelative

-- [utest->req~compiler-behavioral-elaboration~1]
/-- Filtered-out elements with division by zero (`1 / 0`) do not invalidate a
filtered comprehension `sum` or `product`, and yield neutral identities `0`/`1`. -/
theorem filtered_skips_div_zero :
    integer m τ R (.filteredFold .sum (.literal 1) (.not .truth)
      (.binary .divide (.literal 1) (.literal 0))) ρ t = some 0 ∧
    integer m τ R (.filteredFold .product (.literal 1) (.not .truth)
      (.binary .divide (.literal 1) (.literal 0))) ρ t = some 1 := by
  classical
  have hobs : ∀ x, Clafer.Behavioral.FilteredAggregate.formulaObservation τ observation
      (formula m τ R (.not .truth)) ρ t x = some False := by
    intro x
    unfold Clafer.Behavioral.FilteredAggregate.formulaObservation
    have hdef : (formula m τ R (.not .truth)).Defined τ observation (ρ.push {x}) t := True.intro
    have hden : ¬ (formula m τ R (.not .truth)).denote τ observation.canonical true (ρ.push {x}) t := by
      simp [formula, Clafer.Behavioral.Formula.denote, Clafer.Behavioral.polarity]
    simp only [ite_eq_left hdef, Option.some.injEq]
    exact propext (iff_false_intro hden)
  constructor
  · rw [integer_filteredFold]
    change (Clafer.Behavioral.Aggregate.Fold.sum).evalFiltered {R.encode 1} _ _ = some 0
    apply Clafer.Behavioral.FilteredAggregate.foldFiltered_empty_selected .sum (Set.finite_singleton _)
    · intro x _; rw [hobs x]; rfl
    · intro x _ h; rw [hobs x] at h; exact absurd (of_eq_true (Option.some.inj h)) not_false
  · rw [integer_filteredFold]
    change (Clafer.Behavioral.Aggregate.Fold.product).evalFiltered {R.encode 1} _ _ = some 1
    apply Clafer.Behavioral.FilteredAggregate.foldFiltered_empty_selected .product (Set.finite_singleton _)
    · intro x _; rw [hobs x]; rfl
    · intro x _ h; rw [hobs x] at h; exact absurd (of_eq_true (Option.some.inj h)) not_false

-- [utest->req~compiler-behavioral-elaboration~1]
/-- An undefined filter (`1 / 0 = 0`) inside `where` invalidates the filtered
aggregate even when the body is a defined constant. -/
theorem filtered_undefined_filter :
    integer m τ R (.filteredFold .sum (.literal 1)
      (.atom (.primitive (.integerEqual (.binary .divide (.literal 1) (.literal 0)) (.literal 0))))
      (.literal 1)) ρ t = none := by
  classical
  rw [integer_filteredFold]
  change (Clafer.Behavioral.Aggregate.Fold.sum).evalFiltered {R.encode 1} _ _ = none
  apply Clafer.Behavioral.FilteredAggregate.filter_missing_invalidates_fold .sum _ _
    (Set.mem_singleton (R.encode 1))
  unfold Clafer.Behavioral.FilteredAggregate.formulaObservation
  have hndef : ¬ (formula m τ R (.atom (.primitive (.integerEqual
      (.binary .divide (.literal 1) (.literal 0)) (.literal 0))))).Defined τ observation
      (ρ.push {R.encode 1}) t := by
    simp [formula, observation, Clafer.Behavioral.Formula.Defined,
      Clafer.Constraints.lift₂, SemanticsBridge.BehavioralArithmetic.binary,
      Clafer.Behavioral.Arithmetic.Binary.eval, Clafer.Behavioral.Arithmetic.Binary.apply]
  simp [hndef]

-- [utest->req~compiler-behavioral-elaboration~1]
/-- Empty domains evaluate to `0` (`sum`) and `1` (`product`) regardless of body. -/
theorem filtered_empty_domain :
    integer m τ R (.filteredFold .sum (.set .empty) .truth
      (.binary .divide (.literal 1) (.literal 0))) ρ t = some 0 ∧
    integer m τ R (.filteredFold .product (.set .empty) .truth
      (.binary .divide (.literal 1) (.literal 0))) ρ t = some 1 := by
  constructor
  · rw [integer_filteredFold]
    change (Clafer.Behavioral.Aggregate.Fold.sum).evalFiltered ∅ _ _ = some 0
    exact Clafer.Behavioral.FilteredAggregate.foldFiltered_empty .sum _ _
  · rw [integer_filteredFold]
    change (Clafer.Behavioral.Aggregate.Fold.product).evalFiltered ∅ _ _ = some 1
    exact Clafer.Behavioral.FilteredAggregate.foldFiltered_empty .product _ _

-- [utest->req~compiler-behavioral-elaboration~1]
/-- On a mixed two-element domain `{1, 2}`, selecting `v = 1` evaluates `2 / (v - 2) = -2`
while skipping division by zero (`2 / (2 - 2)`) on the filtered-out element `v = 2`. -/
theorem filtered_mixed_domain_skips_div_zero :
    integer m τ R (.filteredFold .sum (.union (.literal 1) (.literal 2))
      (.atom (.primitive (.equal (.set (.var 0)) (.literal 1))))
      (.binary .divide (.literal 2) (.binary .subtract (.extract (.set (.var 0))) (.literal 2))))
      ρ t = some (-2) := by
  classical
  rw [integer_filteredFold_eq_guarded]
  change (Clafer.Behavioral.Aggregate.Fold.sum).eval ({R.encode 1} ∪ {R.encode 2}) _ = some (-2)
  have h12 : R.encode 1 ≠ R.encode 2 := fun h => by
    have := R.encode.injective h; omega
  have hobs1 : Clafer.Behavioral.FilteredAggregate.formulaObservation τ observation
      (formula m τ R (.atom (.primitive (.equal (.set (.var 0)) (.literal 1))))) ρ t (R.encode 1) =
      some True := by
    unfold Clafer.Behavioral.FilteredAggregate.formulaObservation
    have hdef : (formula m τ R (.atom (.primitive (.equal (.set (.var 0)) (.literal 1))))).Defined
        τ observation (ρ.push {R.encode 1}) t := by
      refine ⟨(({R.encode 1} : Set U) = {R.encode 1}), ?_⟩
      rfl
    have hden : (formula m τ R (.atom (.primitive (.equal (.set (.var 0)) (.literal 1))))).denote
        τ observation.canonical true (ρ.push {R.encode 1}) t := by
      change ({R.encode 1} : Set U) = {R.encode 1}
      rfl
    simp only [ite_eq_left hdef, Option.some.injEq]
    exact propext (iff_true_intro hden)
  have hobs2 : Clafer.Behavioral.FilteredAggregate.formulaObservation τ observation
      (formula m τ R (.atom (.primitive (.equal (.set (.var 0)) (.literal 1))))) ρ t (R.encode 2) =
      some False := by
    unfold Clafer.Behavioral.FilteredAggregate.formulaObservation
    have hdef : (formula m τ R (.atom (.primitive (.equal (.set (.var 0)) (.literal 1))))).Defined
        τ observation (ρ.push {R.encode 2}) t := by
      refine ⟨(({R.encode 2} : Set U) = {R.encode 1}), ?_⟩
      rfl
    have hden : ¬ (formula m τ R (.atom (.primitive (.equal (.set (.var 0)) (.literal 1))))).denote
        τ observation.canonical true (ρ.push {R.encode 2}) t := by
      intro h
      change ({R.encode 2} : Set U) = {R.encode 1} at h
      exact h12 (Set.singleton_eq_singleton_iff.mp h).symm
    simp only [ite_eq_left hdef, Option.some.injEq]
    exact propext (iff_false_intro hden)
  have hval1 : integer m τ R (.binary .divide (.literal 2)
      (.binary .subtract (.extract (.set (.var 0))) (.literal 2))) (ρ.push {R.encode 1}) t = some (-2) := by
    have hext : R.extract {R.encode 1} = some 1 := R.extract_encoded 1
    change Clafer.Behavioral.Arithmetic.Binary.divide.eval (some 2)
      (Clafer.Behavioral.Arithmetic.Binary.subtract.eval
        (R.extract {R.encode 1}) (some 2)) = some (-2)
    rw [hext]
    rfl
  have hfin : ({R.encode 1} ∪ {R.encode 2} : Set U).Finite :=
    (Set.finite_singleton _).union (Set.finite_singleton _)
  have hdefAll : ∀ x ∈ ({R.encode 1} ∪ {R.encode 2} : Set U),
      (Clafer.Behavioral.FilteredAggregate.guardedTerm .sum
        (Clafer.Behavioral.FilteredAggregate.formulaObservation τ observation
          (formula m τ R (.atom (.primitive (.equal (.set (.var 0)) (.literal 1))))) ρ t x)
        (integer m τ R (.binary .divide (.literal 2)
          (.binary .subtract (.extract (.set (.var 0))) (.literal 2))) (ρ.push {x}) t)).isSome := by
    rintro x (rfl | rfl)
    · rw [hobs1, Clafer.Behavioral.FilteredAggregate.guardedTerm_some_true _ trivial, hval1]; rfl
    · rw [hobs2, Clafer.Behavioral.FilteredAggregate.guardedTerm_some_false _ not_false]; rfl
  dsimp only [SemanticsBridge.BehavioralArithmetic.fold]
  rw [Clafer.Behavioral.Aggregate.fold_finite .sum hfin _ hdefAll]
  have hfs : hfin.toFinset = {R.encode 1, R.encode 2} := by
    ext x; simp [or_comm]
  rw [hfs, Finset.sum_pair h12, hobs1, hobs2,
    Clafer.Behavioral.FilteredAggregate.guardedTerm_some_true _ trivial, hval1,
    Clafer.Behavioral.FilteredAggregate.guardedTerm_some_false _ not_false]
  rfl

end ClaferCompiler.Tests.BehavioralExpression
