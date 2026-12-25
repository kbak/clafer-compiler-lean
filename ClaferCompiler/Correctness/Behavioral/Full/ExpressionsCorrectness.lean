module

public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsValuesPreservation
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsIntegerStep
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsFoldStep
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsFilteredFoldStep
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsPredicateStep
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsContextStep
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsCountStep
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsFormulaStep

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full.Expressions
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full.Expressions
open IR.Behavioral

variable {v : IR.BehavioralStructural.Validated k} {b : Expression.Ranges.Inputs k}
  {s : Schema} {τ : Trace} {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)}
  {labels : Fin o ↪ Nat} {c : Context n} {ρ : Clafer.Behavioral.Environment (Completion o) n}
  {e : Environment}

-- [proof->req~compiler-behavioral-partial-lowering~1]
/-- Every successful executable pass preserves the original source expression,
including its strict domain, raw truth and both source signs. Only primitive
observations, finite identity labels and checked numerical bounds are premises. -/
theorem lowerAt_preserves (model : ModelRows v b s τ σ labels) (fuel depth : Nat) :
    PassObservation v b s τ σ labels (lowerAt v b fuel depth) := by
  induction depth with
  | zero =>
    constructor <;> intros <;> contradiction
  | succ depth ih =>
    have built := SyntaxBuilt.lowerAt v b fuel depth
    refine {
      set := ?_
      collection := ?_
      integer := ?_
      collections := ?_
      predicate := ?_
      atom := ?_
      formula := ?_ }
    · intro n c ρ e t lets active hc a result vars success
      have h := Sets.lowerAt_set model.primitive hc.context b fuel (depth + 1) a vars success
      exact ⟨h.1, h.2.1⟩
    · intro n c ρ e t lets active hc a result estimate bound vars success
      exact lowerStep_collection model ih hc bound vars success
    · intro n c ρ e t lets active hc a result range bound vars success
      exact integerStep_of_fold model ih hc
        (fun _ _ _ _ _ bound vars success => foldStep model ih built hc bound vars success)
        (fun _ _ _ _ _ _ bound vars success => filteredFoldStep model ih built hc bound vars success)
        bound vars success
    · intro n c ρ e t lets active hc a result estimates bound vars success
      exact lowerStep_collections ih hc bound vars success
    · intro n c ρ e t lets active hc a result bound vars success
      exact predicateStep model ih built hc bound vars success
    · intro n c ρ e t lets active hc a result bound vars success
      cases a with
      | primitive a =>
        cases bound with
        | primitive bound =>
          exact ih.predicate hc a result bound
            (vars.step fun _ _ h => h) success
      | equalClosed a d => exact equalClosedStep model ih built hc bound vars success
      | inContext d a => exact inContextStep model ih hc bound vars success
      | count q arity disjoint d a => exact countStep model ih built hc bound vars success
    · intro n c ρ e t lets active hc a result bound vars success
      exact formulaStep model ih built hc bound vars success

-- [proof->req~compiler-behavioral-partial-lowering~1]
-- [proof->req~compiler-initializer-clocks~1]
/-- The public checked lowering obtains its entire range derivation from the
actual admission result, without assuming any source satisfaction. -/
theorem lower_preserves (model : ModelRows v b s τ σ labels)
    (lexical : LexicalRows v b s τ σ labels c ρ e t lets active) (a : Expression.Formula k n)
    (fuel : Nat) (enough : sizeOf a < fuel)
    (vars : LetAnalysis.VarsOkFormula active (fun i => c.varRigid[i]) a)
    (success : lower v b c a fuel enough = .ok result) :
    FormulaObservation s b.width τ e t σ SemanticsBridge.Behavioral.Expression.observation ρ
      (SemanticsBridge.Behavioral.Expression.formula (Sets.model v) σ completeIntegers a) result lets := by
  cases analyzed : Expression.Ranges.analyze b fuel a c.estimates with
  | error error => simp [lower, analyzed, bind, Except.bind] at success
  | ok checked =>
    have success : (lowerAt v b fuel fuel).formula c a = .ok result := by
      simpa [lower, analyzed, bind, Except.bind] using success
    exact (lowerAt_preserves model fuel fuel).formula lexical a result checked.property vars success

end ClaferCompiler.Correctness.Behavioral.Full.Expressions
