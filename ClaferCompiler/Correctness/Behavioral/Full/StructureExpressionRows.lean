module

public import ClaferCompiler.Correctness.Behavioral.Full.StructureSteps
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsSets

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full

private theorem union_letFree (rs : List Rel) (hrs : ∀ r ∈ rs, r.LetFree)
    (init : Rel) (hi : init.LetFree) : (rs.foldl Rel.union init).LetFree := by
  induction rs generalizing init with
  | nil => exact hi
  | cons r rs ih =>
    apply ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
    intro i hm
    simp only [Rel.union, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm
    rcases hm with h | h
    · exact hi i h
    · exact hrs r List.mem_cons_self i h

private theorem root_letFree (v : IR.BehavioralStructural.Validated k) : (root v).LetFree := by
  intro i hm; simp [root, directPool, Rel.sig] at hm

private theorem live_letFree (v : IR.BehavioralStructural.Validated k) : (live v).LetFree := by
  intro i hm; simp [live, root, directPool, Rel.join, Rel.sig, Rel.field] at hm

private theorem observedLive_letFree (v : IR.BehavioralStructural.Validated k) :
    (observedLive v).LetFree := by
  intro i hm
  simp only [observedLive, Rel.union, Rel.ints, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, reduceCtorEq] at hm
  exact live_letFree v i hm

private theorem pool_letFree (v : IR.BehavioralStructural.Validated k) (d : Fin k) :
    (pool v d).LetFree := by
  unfold pool
  split
  · intro i hm; simp [Rel.ints] at hm
  · apply union_letFree
    · intro r hr
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
      intro i hm; simp [directPool, Rel.sig] at hm
    · intro i hm; simp [Rel.empty] at hm

private theorem head_letFree (v : IR.BehavioralStructural.Validated k) (d : Fin k) :
    (head v d).LetFree := by
  unfold head
  split
  · intro i hm; simp [Rel.ints] at hm
  · intro i hm
    simp only [Rel.inter, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm
    rcases hm with h | h
    · exact pool_letFree v d i h
    · exact live_letFree v i h

private theorem contains_letFree (v : IR.BehavioralStructural.Validated k) (d : Fin k) :
    (contains v d).LetFree := by
  unfold contains
  split
  · intro i hm; simp [Rel.empty] at hm
  · split
    · intro i hm
      simp only [Rel.product, Rel.ints, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, reduceCtorEq] at hm
      exact root_letFree v i hm
    · intro i hm
      simp only [Rel.inter, Rel.transpose, Rel.product, parent, Rel.field,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hm
      rcases hm with h | h
      · exact live_letFree v i h
      · exact head_letFree v d i h

private theorem declaredDeref_letFree (v : IR.BehavioralStructural.Validated k) (d : Fin k) :
    (declaredDeref v d).LetFree := by
  unfold declaredDeref
  split
  · split
    · intro i hm
      simp only [Rel.inter, Rel.product, Rel.values, Rel.ints,
        List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hm
      exact head_letFree v d i hm
    · intro i hm; simp [rawDeref, Rel.field] at hm
  · intro i hm; simp [rawDeref, Rel.field] at hm

private theorem deref_letFree (v : IR.BehavioralStructural.Validated k) (d : Fin k) :
    (deref v d).LetFree := by
  unfold deref
  split
  · intro i hm; simp [Rel.empty] at hm
  · intro i hm
    simp only [Rel.inter, Rel.product, Rel.union, Rel.sig, Rel.ints,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hm
    rcases hm with h | h
    · exact declaredDeref_letFree v _ i h
    · exact head_letFree v d i h

private theorem step_letFree (v : IR.BehavioralStructural.Validated k) (st : IR.Behavioral.Step k) :
    (step v st).LetFree := by
  cases st with
  | parent =>
    intro i hm
    simp only [step, Rel.union, Rel.inter, Rel.product, parent, Rel.field, Rel.sig, Rel.ints,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq] at hm
    rcases hm with h | h
    · exact live_letFree v i h
    · exact root_letFree v i h
  | child d => exact contains_letFree v d
  | deref d => exact deref_letFree v d

namespace TraceRep
variable {v : IR.BehavioralStructural.Validated k}
  {source : ObservedLasso k o steps} {target : Lasso}

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Concrete primitive observations for expression induction. Structural
validity is independently derived by `target_structural_sound`; only table,
scalar range and source structural laws enter this bridge. -/
theorem primitiveRows (rep : TraceRep v source target) (p : Fin k)
    (primitive : (v.core.structural.get p).origin = .integer) (shape : PrimitiveShape v)
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (w : Nat) (positive : 0 < w) (small : w ≤ 16)
    (fits : ∀ t (x : Fin o), Backend.Alloy.fitsInt w (source.valuesAt t)[x] = true)
    (facts : ∀ t f, f ∈ stateFacts v → f.Holds (schema v) w target.unfold [] t)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source)) :
    Sets.PrimitiveRows v (schema v) w
      (Clafer.Behavioral.Structural.observed
        (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
      target.unfold rep.atoms (observedDomain w) := by
  refine {
    injective := rep.atoms.injective
    root := fun e lets t => by
      rw [Rel.eval_letFree (root_term v) (root_letFree v)]
      exact rep.root_completed p w e t
    root_inside := trivial
    live := fun e lets t => by
      rw [Rel.eval_letFree (observedLive_term v) (observedLive_letFree v)]
      exact rep.observedLive_completed p w positive small e t
    pool := fun d e lets t => by
      rw [Rel.eval_letFree (pool_term v d) (pool_letFree v d)]
      exact rep.pool_completed p primitive shape ordinary w positive small e t d
    head := fun d ordinary e lets t => by
      rw [Rel.eval_letFree (head_term v d) (head_letFree v d)]
      exact rep.head_completed p primitive w e t d ordinary
    head_inside := fun d ordinary t => head_inside p primitive w t d ordinary
    step_term := step_term v
    step := ?_
    step_inside := ?_ }
  · intro st finite e lets t
    rw [Rel.eval_letFree (step_term v st) (step_letFree v st)]
    cases st with
    | parent => exact rep.parent_completed p w positive small e t (valid.root_live t)
    | child d =>
      apply Mixed.binary_congr (rep.contains_completed p primitive w e t d finite)
      intro x y
      exact ⟨fun h => ⟨(contains_inside p primitive w t d finite h).1, h⟩, And.right⟩
    | deref d =>
      apply Mixed.binary_congr (rep.deref_completed p primitive w positive small e t (fits t) (facts t) d)
      intro x y
      change _ ↔ x ∈ observedDomain w ∧ x ∈ (completeTrace v p source).live t ∧
        y ∈ (completeTrace v p source).live t ∧ _
      constructor
      · intro h
        exact ⟨(deref_inside p w t d (fits t) h).1, h.choose_spec.2.1.1, valid.target_live h, h⟩
      · exact fun h => h.2.2.2
  · intro st finite t x y inside link
    cases st with
    | parent =>
      cases y with
      | inl y => trivial
      | inr z =>
        have hp := link.1
        cases x with
        | inl x =>
          change source.objects.identities.parent[x].map Sum.inl = some (Sum.inr z) at hp
          simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at hp
        | inr u =>
          change some (Sum.inl source.objects.identities.root) = some (Sum.inr z) at hp
          simp only [Option.some.injEq, reduceCtorEq] at hp
    | child d => exact (contains_inside p primitive w t d finite link).2
    | deref d => exact (deref_inside p w t d (fits t) link.2.2).2

end TraceRep
end ClaferCompiler.Correctness.Behavioral.Full
