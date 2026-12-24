module

public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsPreservation
public import ClaferCompiler.Correctness.Behavioral.Full.ExpressionsTuples

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full.Expressions
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full
open IR.Behavioral
namespace LexicalRows
variable {v : IR.BehavioralStructural.Validated k} {b : Expression.Ranges.Inputs k}
  {s : Schema} {τ : Trace} {σ : Clafer.Behavioral.Trace (Fin k) (Completion o)}
  {labels : Fin o ↪ Nat}
  {c : Backend.Alloy.Behavioral.Full.Expressions.Context n}
  {ρ : Clafer.Behavioral.Environment (Completion o) n} {e : Environment}
  {t : Nat} {lets : LetEnv} {active : Fin n → Bool}

@[simp] theorem pushBool_get (vs : Vector Bool n) (x : Bool) (i : Fin (n + 1)) :
    (Backend.Alloy.Behavioral.Full.Expressions.pushBool vs x)[i] =
      Fin.cases x (fun j => vs[j]) i := by
  cases i using Fin.cases with
  | zero => simp [Backend.Alloy.Behavioral.Full.Expressions.pushBool]
  | succ j => simp [Backend.Alloy.Behavioral.Full.Expressions.pushBool]

theorem pushBool_fun (vs : Vector Bool n) (x : Bool) :
    (fun i : Fin (n + 1) => (Backend.Alloy.Behavioral.Full.Expressions.pushBool vs x)[i]) =
      Fin.cases x (fun j => vs[j]) :=
  funext (pushBool_get vs x)

theorem extend_varRigid (c : Backend.Alloy.Behavioral.Full.Expressions.Context n)
    (xs : Vector Rel arity) (estimate : Expression.Ranges.CollectionEstimate) :
    (fun i : Fin (n + arity) => (c.extend xs estimate).varRigid[i]) =
      LetAnalysis.extendActive (fun j => c.varRigid[j]) arity := by
  funext i
  simp [Backend.Alloy.Behavioral.Full.Expressions.Context.extend, LetAnalysis.extendActive]

theorem shift (h : LexicalRows v b s τ σ labels c ρ e t lets active) (pre : Environment) :
    LexicalRows v b s τ σ labels (c.shift pre.length) ρ (pre ++ e) t lets active := by
  refine ⟨⟨shift_term h.context.this_term _, ?_, h.context.this_inside,
    (fun i => shift_term (h.context.lookup_term i) _), ?_, ?_, h.context.lookup_inside,
    h.context.letRigid_ok⟩, h.ranges, ?_, ?_, h.liveOwner_ok⟩
  · intro u
    change Mixed.Unary _ _ ((Backend.Alloy.Behavioral.shift pre.length c.lexical.this).eval _ _ _ _ _ _)
    rw [shift_eval h.context.this_term]
    exact h.context.this u
  · intro i hi
    change Mixed.Unary _ _ ((Backend.Alloy.Behavioral.shift pre.length (c.lexical.lookup i)).eval _ _ _ _ _ _)
    rw [shift_eval (h.context.lookup_term i)]
    exact h.context.lookup i hi
  · intro i hi hrig u
    change Mixed.Unary _ _ ((Backend.Alloy.Behavioral.shift pre.length (c.lexical.lookup i)).eval _ _ _ _ _ _)
    rw [shift_eval (h.context.lookup_term i)]
    exact h.context.lookup_rigid i hi hrig u
  · intro entry he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    have stable := h.aliases r hr
    refine ⟨shift_term stable.term _, ?_⟩
    intro u₁ u₂ row
    rw [shift_eval stable.term, shift_eval stable.term]
    exact stable.rows u₁ u₂ row
  · intro x hx
    obtain ⟨r, hr, rows⟩ := h.cover x hx
    refine ⟨Backend.Alloy.Behavioral.shift pre.length r,
      List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    intro u
    rw [shift_eval (h.aliases r hr).term]
    exact rows u

theorem push (h : LexicalRows v b s τ σ labels c ρ e t lets active) (r : Rel)
    (estimate : Expression.Ranges.CollectionEstimate) (S : Set (Completion o))
    (term : r.Term) (rows : ∀ u, Mixed.Unary (completionAtom labels) S (r.eval s b.width τ e u lets))
    (inside : S ⊆ observedDomain b.width) (bound : Ranges.CollectionBound completeIntegers estimate S) :
    LexicalRows v b s τ σ labels (c.push r estimate) (ρ.push S) e t lets (Fin.cases true active) := by
  refine ⟨⟨h.context.this_term, h.context.this, h.context.this_inside, ?_, ?_, ?_, ?_,
    h.context.letRigid_ok⟩, h.ranges.push bound, h.aliases, h.cover, h.liveOwner_ok⟩
  · intro i
    exact Fin.cases term h.context.lookup_term i
  · intro i hi
    cases i using Fin.cases with
    | zero => exact rows t
    | succ j => exact h.context.lookup j hi
  · intro i hi hrig u
    cases i using Fin.cases with
    | zero => exact rows u
    | succ j =>
      have hj : c.varRigid[j] = true := by
        rw [Backend.Alloy.Behavioral.Full.Expressions.Context.push, pushBool_get] at hrig
        exact hrig
      exact h.context.lookup_rigid j hi hj u
  · intro i
    exact Fin.cases inside h.context.lookup_inside i

theorem extend (h : LexicalRows v b s τ σ labels c ρ e t lets active)
    (decode : Rel → Completion o) (xs : Vector Rel arity)
    (estimate : Expression.Ranges.CollectionEstimate)
    (terms : ∀ i : Fin arity, (xs[i]).Term)
    (rows : ∀ (i : Fin arity) u, Mixed.Unary (completionAtom labels) {decode xs[i]}
      ((xs[i]).eval s b.width τ e u lets))
    (inside : ∀ i : Fin arity, decode xs[i] ∈ observedDomain b.width)
    (bound : ∀ i : Fin arity, Ranges.CollectionBound completeIntegers
      (Expression.Ranges.singleton estimate) {decode xs[i]}) :
    LexicalRows v b s τ σ labels (c.extend xs estimate)
      (SemanticsBridge.Behavioral.Grouped.extend ρ arity (Tuples.assignment decode xs)) e
      t lets (LetAnalysis.extendActive active arity) := by
  refine ⟨Tuples.context_extend h.context decode xs estimate terms rows inside,
    ⟨h.ranges.this, ?_⟩, h.aliases, h.cover, h.liveOwner_ok⟩
  intro i
  by_cases hi : i.val < arity
  · have index : arity - (arity - (i.val + 1) + 1) = i.val := by omega
    simpa [Backend.Alloy.Behavioral.Full.Expressions.Context.extend,
      Expression.Ranges.extend, SemanticsBridge.Behavioral.Grouped.extend,
      Tuples.assignment, hi, index] using bound ⟨i.val, hi⟩
  · simpa [Backend.Alloy.Behavioral.Full.Expressions.Context.extend,
      Expression.Ranges.extend, SemanticsBridge.Behavioral.Grouped.extend, hi] using
      h.ranges.lookup (⟨i.val - arity, by omega⟩ : Fin n)

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem enterLet (h : LexicalRows v b s τ σ labels c ρ e t lets active)
    (r : Rel) (estimate : Expression.Ranges.CollectionEstimate) (rigid : Bool)
    (S : Set (Completion o))
    (rows : Mixed.Unary (completionAtom labels) S (r.eval s b.width τ e t lets))
    (hstable : rigid = true → Stable s b.width τ e r lets)
    (inside : S ⊆ observedDomain b.width) (bound : Ranges.CollectionBound completeIntegers estimate S) :
    LexicalRows v b s τ σ labels (c.enterLet estimate rigid) (ρ.push S) e t
      ((fun u => r.eval s b.width τ e u lets) :: lets) (Fin.cases true active) := by
  let fn : Nat → Relation := fun u => r.eval s b.width τ e u lets
  have hshift (q : Rel) (hq : q.Term) (u : Nat) :
      (Backend.Alloy.Behavioral.shiftLet 1 q).eval s b.width τ e u (fn :: lets) =
        q.eval s b.width τ e u lets := by
    simpa [List.length_singleton] using shiftLet_eval hq s b.width τ e [fn] lets u
  refine ⟨⟨shiftLet_term h.context.this_term 1, ?_, h.context.this_inside, ?_, ?_, ?_, ?_, ?_⟩,
    h.ranges.push bound, ?_, ?_, h.liveOwner_ok⟩
  · intro u
    change Mixed.Unary _ _ ((Backend.Alloy.Behavioral.shiftLet 1 c.lexical.this).eval s b.width τ e u (fn :: lets))
    rw [hshift _ h.context.this_term u]
    exact h.context.this u
  · intro i
    exact Fin.cases (.letVar 0) (fun j => shiftLet_term (h.context.lookup_term j) 1) i
  · intro i hi
    cases i using Fin.cases with
    | zero => exact rows
    | succ j =>
      change Mixed.Unary _ _ ((Backend.Alloy.Behavioral.shiftLet 1 (c.lexical.lookup j)).eval s b.width τ e t (fn :: lets))
      rw [hshift _ (h.context.lookup_term j) t]
      exact h.context.lookup j hi
  · intro i hi hrig u
    cases i using Fin.cases with
    | zero =>
      have hr : rigid = true := by
        rw [Backend.Alloy.Behavioral.Full.Expressions.Context.enterLet, pushBool_get] at hrig
        exact hrig
      intro row
      change row ∈ r.eval s b.width τ e u lets ↔ _
      rw [(hstable hr).rows u t row]
      exact rows row
    | succ j =>
      have hj : c.varRigid[j] = true := by
        rw [Backend.Alloy.Behavioral.Full.Expressions.Context.enterLet, pushBool_get] at hrig
        exact hrig
      change Mixed.Unary _ _ ((Backend.Alloy.Behavioral.shiftLet 1 (c.lexical.lookup j)).eval s b.width τ e u (fn :: lets))
      rw [hshift _ (h.context.lookup_term j) u]
      exact h.context.lookup_rigid j hi hj u
  · intro i
    exact Fin.cases inside h.context.lookup_inside i
  · intro i hi
    cases i with
    | zero =>
      have hr : rigid = true := by
        simpa [Backend.Alloy.Behavioral.Full.Expressions.Context.enterLet] using hi
      exact ⟨fn, rfl, (hstable hr).rows⟩
    | succ j =>
      exact h.context.letRigid_ok j hi
  · intro entry he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    have stable := h.aliases q hq
    refine ⟨shiftLet_term stable.term 1, ?_⟩
    intro u₁ u₂ row
    rw [hshift _ stable.term u₁, hshift _ stable.term u₂]
    exact stable.rows u₁ u₂ row
  · intro x hx
    obtain ⟨q, hq, qrows⟩ := h.cover x hx
    refine ⟨Backend.Alloy.Behavioral.shiftLet 1 q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
    intro u
    rw [hshift _ (h.aliases q hq).term u]
    exact qrows u

-- [proof->req~compiler-behavioral-partial-lowering~1]
theorem enterTemporal (h : LexicalRows v b s τ σ labels c ρ e t lets active)
    (laws : LetAnalysis.StructuralLaws v σ) (j : Nat) :
    LexicalRows v b s τ σ labels (c.enterTemporal v.core.structural.root.val) ρ e j lets
      (fun i => active i && c.varRigid[i]) := by
  refine ⟨⟨h.context.this_term, h.context.this, h.context.this_inside, h.context.lookup_term,
    ?_, ?_, h.context.lookup_inside, h.context.letRigid_ok⟩, h.ranges, h.aliases, h.cover, ?_⟩
  · intro i hi
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp hi
    exact h.context.lookup_rigid i ha hr j
  · intro i hi _ u
    obtain ⟨ha, hr⟩ := Bool.and_eq_true_iff.mp hi
    exact h.context.lookup_rigid i ha hr u
  · intro d hd
    simp only [Backend.Alloy.Behavioral.Full.Expressions.Context.enterTemporal] at hd
    split at hd
    · rename_i hroot
      have hcr : c.liveOwner = some v.core.structural.root.val := beq_iff_eq.mp hroot
      have hdr : d = v.core.structural.root := Fin.ext (Option.some.inj hd).symm
      subst hdr
      have hmem := h.liveOwner_ok v.core.structural.root hcr
      have hthis : ρ.this = σ.identities.root := (laws.root_head t ρ.this).mp hmem
      exact (laws.root_head j ρ.this).mpr hthis
    · cases hd

end LexicalRows
end ClaferCompiler.Correctness.Behavioral.Full.Expressions
