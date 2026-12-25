module

public import ClaferCompiler.Correctness.Behavioral.Full.SymmetryProjection

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full
open IR.BehavioralStructural

private theorem vector_getElem_ofFn_fin {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f)[i] = f i := by simp

private theorem vector_getElem_map_fin {α β : Type} {n : Nat} (f : α → β) (v : Vector α n)
    (i : Fin n) : (v.map f)[i] = f v[i] := by simp

/-! ## Containment subtree fixed-point properties -/

private theorem subtreeStep_ge (v : Validated k) (s : Vector Bool k) (e : Fin k)
    (h : s[e] = true) : (subtreeStep v s)[e] = true := by
  simp only [subtreeStep, vector_getElem_ofFn_fin, h, Bool.true_or]

private theorem subtreeStep_mono (v : Validated k) (a b : Vector Bool k)
    (hle : ∀ e : Fin k, a[e] = true → b[e] = true) (e : Fin k)
    (h : (subtreeStep v a)[e] = true) : (subtreeStep v b)[e] = true := by
  simp only [subtreeStep, vector_getElem_ofFn_fin, Bool.or_eq_true] at h ⊢
  rcases h with ha | hpar
  · exact Or.inl (hle e ha)
  · right
    cases hp : (v.core.structural.get e).parent with
    | none => simp [hp] at hpar
    | some q =>
      simp only [hp] at hpar ⊢
      obtain ⟨e', _, he'⟩ := List.any_eq_true.mp hpar
      simp only [Bool.and_eq_true] at he'
      exact List.any_eq_true.mpr ⟨e', List.mem_finRange e', by
        simp only [Bool.and_eq_true, hle e' he'.1, he'.2, and_self]⟩

private theorem subtreeLoop_ge (v : Validated k) :
    ∀ n (s : Vector Bool k) (e : Fin k), s[e] = true → (subtreeLoop v n s)[e] = true
  | 0, _, _, h => h
  | n + 1, s, e, h => by
    change (let next := subtreeStep v s; if next == s then s else subtreeLoop v n next)[e] = true
    dsimp only
    split
    · exact h
    · exact subtreeLoop_ge v n (subtreeStep v s) e (subtreeStep_ge v s e h)

private theorem subtreeLoop_prefixpoint (v : Validated k) (u : Vector Bool k)
    (hpre : ∀ e : Fin k, (subtreeStep v u)[e] = true → u[e] = true) :
    ∀ n (a : Vector Bool k),
      (∀ e : Fin k, a[e] = true → u[e] = true) →
      ∀ e : Fin k, (subtreeLoop v n a)[e] = true → u[e] = true
  | 0, _, hle, e, h => hle e h
  | n + 1, a, hle, e, h => by
    change (let next := subtreeStep v a; if next == a then a else subtreeLoop v n next)[e] = true at h
    dsimp only at h
    split at h
    · exact hle e h
    · exact subtreeLoop_prefixpoint v u hpre n (subtreeStep v a)
        (fun x hx => hpre x (subtreeStep_mono v a u hle x hx)) e h

private def countFalse (s : Vector Bool k) : Nat :=
  ((List.finRange k).filter fun e => !s[e]).length

private theorem countFalse_le (s : Vector Bool k) : countFalse s ≤ k := by
  unfold countFalse
  exact (List.length_filter_le _ _).trans (by simp)

private theorem countFalse_eq_zero_iff (s : Vector Bool k) :
    countFalse s = 0 ↔ ∀ e : Fin k, s[e] = true := by
  unfold countFalse
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h e
    have := h e (List.mem_finRange e)
    simpa using this
  · intro h e _
    simp [h e]

private theorem countFalse_lt_of_step_ne (v : Validated k) (s : Vector Bool k)
    (hne : subtreeStep v s ≠ s) :
    countFalse (subtreeStep v s) < countFalse s := by
  classical
  have hex : ∃ e₀ : Fin k, s[e₀] = false ∧ (subtreeStep v s)[e₀] = true := by
    by_contra hall
    push Not at hall
    apply hne
    ext i hi
    let e : Fin k := ⟨i, hi⟩
    cases hs : s[e] with
    | true => exact subtreeStep_ge v s e hs
    | false =>
      have := hall e hs
      cases hst : (subtreeStep v s)[e] with
      | false => rfl
      | true => exact absurd hst this
  obtain ⟨e₀, hs₀, hst₀⟩ := hex
  let S1 : Finset (Fin k) := Finset.univ.filter fun e => !(subtreeStep v s)[e] = true
  let S2 : Finset (Fin k) := Finset.univ.filter fun e => !s[e] = true
  have hcard1 : countFalse (subtreeStep v s) = S1.card := by
    unfold countFalse
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
    congr 1; ext e; simp [S1]
  have hcard2 : countFalse s = S2.card := by
    unfold countFalse
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
    congr 1; ext e; simp [S2]
  rw [hcard1, hcard2]
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro e he
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at he ⊢
    cases hs : s[e] with
    | false => rfl
    | true =>
      have hge := subtreeStep_ge v s e hs
      simp [hge] at he
  · intro heq
    have hmem : e₀ ∈ S2 := by simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, hs₀]; decide
    rw [← heq] at hmem
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, hst₀] at hmem
    exact absurd hmem (by decide)

private theorem subtreeLoop_fixpoint_of_le (v : Validated k) :
    ∀ n (s : Vector Bool k), countFalse s ≤ n →
      subtreeStep v (subtreeLoop v n s) = subtreeLoop v n s
  | 0, s, hle => by
    have hall : ∀ e : Fin k, s[e] = true := (countFalse_eq_zero_iff s).mp (Nat.eq_zero_of_le_zero hle)
    ext i hi
    let e : Fin k := ⟨i, hi⟩
    have h1 : s[e] = true := hall e
    have h2 : (subtreeStep v s)[e] = true := subtreeStep_ge v s e h1
    change (subtreeStep v s)[e] = s[e]
    rw [h1, h2]
  | n + 1, s, hle => by
    change subtreeStep v (let next := subtreeStep v s; if next == s then s else subtreeLoop v n next) =
      (let next := subtreeStep v s; if next == s then s else subtreeLoop v n next)
    dsimp only
    split
    · next heq => exact beq_iff_eq.mp heq
    · next hne =>
      have hne' : subtreeStep v s ≠ s := fun h => hne (beq_iff_eq.mpr h)
      have hlt := countFalse_lt_of_step_ne v s hne'
      exact subtreeLoop_fixpoint_of_le v n (subtreeStep v s) (by omega)

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem containmentSubtree_fixpoint (v : Validated k) (seed : Fin k → Bool) :
    subtreeStep v (containmentSubtree v seed) = containmentSubtree v seed :=
  subtreeLoop_fixpoint_of_le v k (Vector.ofFn seed) (countFalse_le _)

theorem containmentSubtree_seed (v : Validated k) (seed : Fin k → Bool) (d : Fin k)
    (h : seed d = true) : (containmentSubtree v seed)[d] = true :=
  subtreeLoop_ge v k (Vector.ofFn seed) d (by simpa [vector_getElem_ofFn_fin] using h)

theorem containmentSubtree_step (v : Validated k) (seed : Fin k → Bool) {e e' q : Fin k}
    (he' : (containmentSubtree v seed)[e'] = true)
    (hpar : (v.core.structural.get e).parent = some q)
    (hanc : q ∈ v.analysis.ancestors[e']) :
    (containmentSubtree v seed)[e] = true := by
  rw [← containmentSubtree_fixpoint v seed]
  simp only [subtreeStep, vector_getElem_ofFn_fin, hpar, Bool.or_eq_true]
  right
  exact List.any_eq_true.mpr ⟨e', List.mem_finRange e', by
    simp only [Bool.and_eq_true, he', List.contains_iff_mem.mpr hanc, and_self]⟩

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem containmentSubtree_exists_seed (v : Validated k) (seed : Fin k → Bool) (e : Fin k)
    (h : (containmentSubtree v seed)[e] = true) :
    ∃ d : Fin k, seed d = true ∧ (containmentSubtree v (fun x => x == d))[e] = true := by
  let u : Vector Bool k := Vector.ofFn fun x =>
    (List.finRange k).any fun d => seed d && (containmentSubtree v (fun y => y == d))[x]
  have hpre : ∀ x : Fin k, (subtreeStep v u)[x] = true → u[x] = true := by
    intro x hx
    simp only [subtreeStep, vector_getElem_ofFn_fin, Bool.or_eq_true] at hx
    rcases hx with hux | hpar
    · exact hux
    · cases hp : (v.core.structural.get x).parent with
      | none => simp [hp] at hpar
      | some q =>
        simp only [hp] at hpar
        obtain ⟨x', _, hx'⟩ := List.any_eq_true.mp hpar
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hx'
        obtain ⟨hux', hqAnc⟩ := hx'
        simp only [u, vector_getElem_ofFn_fin] at hux' ⊢
        obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hux'
        simp only [Bool.and_eq_true] at hd
        exact List.any_eq_true.mpr ⟨d, List.mem_finRange d, by
          simp [hd.1, containmentSubtree_step v (fun y => y == d) hd.2 hp hqAnc]⟩
  have hbase : ∀ x : Fin k, (Vector.ofFn seed)[x] = true → u[x] = true := by
    intro x hx
    rw [vector_getElem_ofFn_fin] at hx
    simp only [u, vector_getElem_ofFn_fin]
    exact List.any_eq_true.mpr ⟨x, List.mem_finRange x, by
      simp [hx, containmentSubtree_seed v (fun y => y == x) x (by simp)]⟩
  have hue := subtreeLoop_prefixpoint v u hpre k (Vector.ofFn seed) hbase e h
  simp only [u, vector_getElem_ofFn_fin] at hue
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hue
  simp only [Bool.and_eq_true] at hd
  exact ⟨d, hd.1, hd.2⟩

theorem containmentSubtree_noExact (v : Validated k) (b : Bounds) (seed : Fin k → Bool)
    (hseed : ∀ d : Fin k, seed d = true → noExactInSubtree v b d = true)
    (e a : Fin k) (he : (containmentSubtree v seed)[e] = true)
    (hanc : a ∈ v.analysis.ancestors[e]) :
    (declaredScope v b a).exact = false := by
  obtain ⟨d, hd, hsub⟩ := containmentSubtree_exists_seed v seed e he
  have hne := hseed d hd
  unfold noExactInSubtree at hne
  have hrow := List.all_eq_true.mp hne e (List.mem_finRange e)
  simp only [hsub, Bool.not_true, Bool.false_or] at hrow
  have hrowA := List.all_eq_true.mp hrow a hanc
  simpa using hrowA

/-! ## Ever-live pruning of `ObservedLasso` -/

def everLive (source : ObservedLasso k o steps) (x : Fin o) : Bool :=
  (List.finRange steps).any fun idx => (source.objects.frames[idx]).live[x]

theorem everLive_iff (source : ObservedLasso k o steps) (x : Fin o) :
    everLive source x = true ↔ ∃ t : Nat, (source.objects.at t).live[x] = true := by
  unfold everLive
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨idx, hidx⟩
    refine ⟨idx.val, ?_⟩
    have hindex : source.objects.index idx.val = idx := by
      simp [IR.Behavioral.Lasso.index, idx.isLt]
    simpa [IR.Behavioral.Lasso.at, hindex] using hidx
  · rintro ⟨t, ht⟩
    exact ⟨source.objects.index t, ht⟩

section Prune

variable {k o steps : Nat}
variable (source : ObservedLasso k o steps) (keep : Fin o → Bool)

abbrev PruneSub (keep : Fin o → Bool) := {x : Fin o // keep x = true}

def pruneSize (keep : Fin o → Bool) : Nat := Fintype.card (PruneSub keep)

def pruneEquiv (keep : Fin o → Bool) : PruneSub keep ≃ Fin (pruneSize keep) :=
  Fintype.equivFin (PruneSub keep)

def pruneEmb (keep : Fin o → Bool) : Fin (pruneSize keep) ↪ Fin o where
  toFun := fun i => ((pruneEquiv keep).symm i).val
  inj' := fun _ _ h => (pruneEquiv keep).symm.injective (Subtype.ext h)

def pruneInv (keep : Fin o → Bool) (x : Fin o) (hx : keep x = true) : Fin (pruneSize keep) :=
  pruneEquiv keep ⟨x, hx⟩

theorem pruneEmb_keep (i : Fin (pruneSize keep)) : keep (pruneEmb keep i) = true :=
  ((pruneEquiv keep).symm i).property

@[simp] theorem pruneEmb_pruneInv (x : Fin o) (hx : keep x = true) :
    pruneEmb keep (pruneInv keep x hx) = x := by
  change ((pruneEquiv keep).symm (pruneEquiv keep ⟨x, hx⟩)).val = x
  simp

@[simp] theorem pruneInv_pruneEmb (i : Fin (pruneSize keep)) :
    pruneInv keep (pruneEmb keep i) (pruneEmb_keep keep i) = i := by
  unfold pruneInv
  convert (pruneEquiv keep).apply_symm_apply i
  rfl

theorem pruneSize_le : pruneSize keep ≤ o := by
  simpa [pruneSize, PruneSub] using Fintype.card_subtype_le (p := fun x : Fin o => keep x = true)

def pruneIdentities
    (hroot : keep source.objects.identities.root = true)
    (hpar : ∀ x y, source.objects.identities.parent[x] = some y →
      keep x = true → keep y = true) :
    IR.Behavioral.Identities k (pruneSize keep) where
  ids := Vector.ofFn fun i => source.objects.identities.ids[pruneEmb keep i]
  root := pruneInv keep source.objects.identities.root hroot
  directType := Vector.ofFn fun i => source.objects.identities.directType[pruneEmb keep i]
  parent := Vector.ofFn fun i =>
    match hp : source.objects.identities.parent[pruneEmb keep i] with
    | none => none
    | some y => some (pruneInv keep y (hpar _ y hp (pruneEmb_keep keep i)))

def pruneFrame (fr : IR.Behavioral.Frame k o) : IR.Behavioral.Frame k (pruneSize keep) where
  live := Vector.ofFn fun i => fr.live[pruneEmb keep i]
  references := fr.references.filterMap fun (d, x, y) =>
    if hx : keep x = true then
      if hy : keep y = true then some (d, pruneInv keep x hx, pruneInv keep y hy) else none
    else none

def pruneObservedLasso
    (hroot : keep source.objects.identities.root = true)
    (hpar : ∀ x y, source.objects.identities.parent[x] = some y →
      keep x = true → keep y = true) :
    ObservedLasso k (pruneSize keep) steps where
  objects := {
    identities := pruneIdentities source keep hroot hpar
    frames := source.objects.frames.map (pruneFrame keep)
    loop := source.objects.loop
  }
  values := source.values.map fun vals => Vector.ofFn fun i => vals[pruneEmb keep i]

@[simp] theorem pruneObservedLasso_index (hroot hpar) (t : Nat) :
    (pruneObservedLasso source keep hroot hpar).objects.index t = source.objects.index t := by
  simp [IR.Behavioral.Lasso.index, pruneObservedLasso]

@[simp] theorem pruneObservedLasso_at_live (hroot hpar) (t : Nat) (i : Fin (pruneSize keep)) :
    ((pruneObservedLasso source keep hroot hpar).objects.at t).live[i] =
      (source.objects.at t).live[pruneEmb keep i] := by
  simp only [IR.Behavioral.Lasso.at, pruneObservedLasso_index]
  simp only [pruneObservedLasso, vector_getElem_map_fin, pruneFrame, vector_getElem_ofFn_fin]

@[simp] theorem pruneObservedLasso_directType (hroot hpar) (i : Fin (pruneSize keep)) :
    (pruneObservedLasso source keep hroot hpar).objects.identities.directType[i] =
      source.objects.identities.directType[pruneEmb keep i] := by
  simp only [pruneObservedLasso, pruneIdentities, vector_getElem_ofFn_fin]

@[simp] theorem pruneObservedLasso_ids (hroot hpar) (i : Fin (pruneSize keep)) :
    (pruneObservedLasso source keep hroot hpar).objects.identities.ids[i] =
      source.objects.identities.ids[pruneEmb keep i] := by
  simp only [pruneObservedLasso, pruneIdentities, vector_getElem_ofFn_fin]

@[simp] theorem pruneObservedLasso_valuesAt (hroot hpar) (t : Nat) (i : Fin (pruneSize keep)) :
    ((pruneObservedLasso source keep hroot hpar).valuesAt t)[i] =
      (source.valuesAt t)[pruneEmb keep i] := by
  simp only [ObservedLasso.valuesAt, pruneObservedLasso_index]
  simp only [pruneObservedLasso, vector_getElem_map_fin, vector_getElem_ofFn_fin]

theorem pruneObservedLasso_parent_map (hroot hpar) (i : Fin (pruneSize keep)) :
    ((pruneObservedLasso source keep hroot hpar).objects.identities.parent[i]).map (pruneEmb keep) =
      source.objects.identities.parent[pruneEmb keep i] := by
  simp only [pruneObservedLasso, pruneIdentities, vector_getElem_ofFn_fin]
  split
  · next hp => simpa using hp.symm
  · next y hp => simp [hp]

theorem pruneObservedLasso_references_iff (hroot hpar) (t : Nat) (d : Fin k)
    (i j : Fin (pruneSize keep)) :
    (d, i, j) ∈ ((pruneObservedLasso source keep hroot hpar).objects.at t).references ↔
      (d, pruneEmb keep i, pruneEmb keep j) ∈ (source.objects.at t).references := by
  simp only [IR.Behavioral.Lasso.at, pruneObservedLasso_index]
  simp only [pruneObservedLasso, vector_getElem_map_fin, pruneFrame, List.mem_filterMap]
  constructor
  · rintro ⟨⟨d', x, y⟩, hmem, hres⟩
    split at hres
    · next hx =>
      split at hres
      · next hy =>
        cases hres
        simpa using hmem
      · cases hres
    · cases hres
  · intro hmem
    refine ⟨(d, pruneEmb keep i, pruneEmb keep j), hmem, ?_⟩
    simp [pruneEmb_keep]

private theorem filterMap_nodup_of_inj {α β : Type*} {f : α → Option β} {l : List α}
    (hnodup : l.Nodup) (hinj : ∀ a₁ a₂ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    obtain ⟨hnotmem, hnodup'⟩ := List.nodup_cons.mp hnodup
    cases hfa : f a with
    | none => simpa [hfa] using ih hnodup'
    | some b =>
      simp only [List.filterMap_cons, hfa, List.nodup_cons]
      refine ⟨?_, ih hnodup'⟩
      intro hb
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      have heq := hinj a a' b hfa hfa'
      subst heq
      exact hnotmem ha'

theorem pruneObservedLasso_references_nodup (hroot hpar) (t : Nat)
    (hnodup : (source.objects.at t).references.Nodup) :
    ((pruneObservedLasso source keep hroot hpar).objects.at t).references.Nodup := by
  simp only [IR.Behavioral.Lasso.at, pruneObservedLasso_index]
  simp only [pruneObservedLasso, vector_getElem_map_fin, pruneFrame]
  apply filterMap_nodup_of_inj hnodup
  rintro ⟨d₁, x₁, y₁⟩ ⟨d₂, x₂, y₂⟩ ⟨d, i, j⟩ h1 h2
  split at h1
  · next hx1 =>
    split at h1
    · next hy1 =>
      have h1' := Option.some.inj h1
      have hd1 : d₁ = d := congrArg Prod.fst h1'
      have hi1 : pruneInv keep x₁ hx1 = i := congrArg (fun p => p.2.1) h1'
      have hj1 : pruneInv keep y₁ hy1 = j := congrArg (fun p => p.2.2) h1'
      split at h2
      · next hx2 =>
        split at h2
        · next hy2 =>
          have h2' := Option.some.inj h2
          have hd2 : d₂ = d := congrArg Prod.fst h2'
          have hi2 : pruneInv keep x₂ hx2 = i := congrArg (fun p => p.2.1) h2'
          have hj2 : pruneInv keep y₂ hy2 = j := congrArg (fun p => p.2.2) h2'
          have hx : x₁ = x₂ := by
            have := congrArg (pruneEmb keep) (hi1.trans hi2.symm)
            simpa using this
          have hy : y₁ = y₂ := by
            have := congrArg (pruneEmb keep) (hj1.trans hj2.symm)
            simpa using this
          subst hd1; subst hd2; subst hx; subst hy; rfl
        · cases h2
      · cases h2
    · cases h1
  · cases h1

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Pruning never-live objects preserves `ObservesCompletion` against an arbitrary
source trace `τ` via composition with `pruneEmb`. -/
theorem prune_observesCompletion_of {U : Type} (v : Validated k) (p : Fin k)
    {τ : Clafer.Behavioral.Trace (Fin k) U} {R : Clafer.Constraints.IntegerRealization U}
    {objects : Fin o ↪ U}
    (hobs : ObservesCompletion v p source τ R objects)
    (hroot : keep source.objects.identities.root = true)
    (hpar : ∀ x y, source.objects.identities.parent[x] = some y →
      keep x = true → keep y = true)
    (hlive : ∀ t x, (source.objects.at t).live[x] = true → keep x = true) :
    ObservesCompletion v p (pruneObservedLasso source keep hroot hpar) τ R
      ((pruneEmb keep).trans objects) where
  disjoint := fun i => hobs.disjoint (pruneEmb keep i)
  root := by
    change objects (pruneEmb keep (pruneInv keep source.objects.identities.root hroot)) = _
    rw [pruneEmb_pruneInv]
    exact hobs.root
  objectType := fun i => by
    change τ.identities.directType (objects (pruneEmb keep i)) = _
    rw [pruneObservedLasso_directType]
    exact hobs.objectType (pruneEmb keep i)
  integerType := hobs.integerType
  objectParent := fun i => by
    change τ.identities.parent (objects (pruneEmb keep i)) = _
    rw [hobs.objectParent (pruneEmb keep i), ← pruneObservedLasso_parent_map source keep hroot hpar i]
    simp [Option.map_map, Function.comp_def]
  integerParent := fun z => by
    change τ.identities.parent (R.encode z) =
      some (objects (pruneEmb keep (pruneInv keep source.objects.identities.root hroot)))
    rw [pruneEmb_pruneInv]
    exact hobs.integerParent z
  objectLive := fun t i => by
    change objects (pruneEmb keep i) ∈ τ.live t ↔ _
    rw [pruneObservedLasso_at_live]
    exact hobs.objectLive t (pruneEmb keep i)
  integerLive := hobs.integerLive
  objectReferences := fun t d i j => by
    change τ.deref t d (objects (pruneEmb keep i)) (objects (pruneEmb keep j)) ↔ _
    rw [pruneObservedLasso_references_iff]
    exact hobs.objectReferences t d (pruneEmb keep i) (pruneEmb keep j)
  scalarReferences := fun t d i z => by
    change τ.deref t d (objects (pruneEmb keep i)) (R.encode z) ↔ _
    rw [pruneObservedLasso_at_live, pruneObservedLasso_directType, pruneObservedLasso_valuesAt]
    exact hobs.scalarReferences t d (pruneEmb keep i) z
  integerReferences := hobs.integerReferences
  liveCovered := fun t y hy => by
    rcases hobs.liveCovered t y hy with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · have hxLive : (source.objects.at t).live[x] = true := (hobs.objectLive t x).mp hy
      have hxKeep : keep x = true := hlive t x hxLive
      exact Or.inl ⟨pruneInv keep x hxKeep, by simp⟩
    · exact Or.inr ⟨z, rfl⟩

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem prune_observesCompletion (v : Validated k) (p : Fin k)
    (hroot : keep source.objects.identities.root = true)
    (hpar : ∀ x y, source.objects.identities.parent[x] = some y →
      keep x = true → keep y = true)
    (hlive : ∀ t x, (source.objects.at t).live[x] = true → keep x = true) :
    ObservesCompletion v p (pruneObservedLasso source keep hroot hpar)
      (completeTrace v p source) completeIntegers
      ((pruneEmb keep).trans ⟨Sum.inl, Sum.inl_injective⟩) :=
  prune_observesCompletion_of source keep v p (observesCompletion_self v p source) hroot hpar hlive

private theorem fitsInt_nat_of_le {w a b : Nat} (hle : a ≤ b)
    (hfit : Backend.Alloy.fitsInt w (Int.ofNat b) = true) :
    Backend.Alloy.fitsInt w (Int.ofNat a) = true := by
  simp only [Backend.Alloy.fitsInt, Backend.Alloy.minInt, Bool.and_eq_true,
    Int.ofNat_eq_natCast, decide_eq_true_eq] at hfit ⊢
  refine ⟨⟨⟨hfit.1.1.1, hfit.1.1.2⟩,
    decide_eq_true (le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)) (Int.natCast_nonneg a))⟩, ?_⟩
  omega

private theorem ncard_prune_le (P : Fin o → Prop) :
    {i : Fin (pruneSize keep) | P (pruneEmb keep i)}.ncard ≤ {x : Fin o | P x}.ncard := by
  have hsub : (pruneEmb keep) '' {i : Fin (pruneSize keep) | P (pruneEmb keep i)} ⊆ {x : Fin o | P x} := by
    rintro _ ⟨i, hi, rfl⟩; exact hi
  rw [← Set.ncard_image_of_injective _ (pruneEmb keep).injective]
  exact Set.ncard_le_ncard hsub

private theorem ncard_prune_eq_of_imp (P : Fin o → Prop) (himp : ∀ x, P x → keep x = true) :
    {i : Fin (pruneSize keep) | P (pruneEmb keep i)}.ncard = {x : Fin o | P x}.ncard := by
  have heq : (pruneEmb keep) '' {i : Fin (pruneSize keep) | P (pruneEmb keep i)} = {x : Fin o | P x} := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      exact ⟨pruneInv keep x (himp x hx), by simpa using hx, pruneEmb_pruneInv keep x _⟩
  rw [← Set.ncard_image_of_injective _ (pruneEmb keep).injective, heq]

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Pruning preserves `Fits v p _ b` whenever every exact-scoped declaration's
instances are retained by `keep`. -/
theorem prune_fits (v : Validated k) (p : Fin k) (b : Bounds)
    (fit : Fits v p source b)
    (hroot : keep source.objects.identities.root = true)
    (hpar : ∀ x y, source.objects.identities.parent[x] = some y →
      keep x = true → keep y = true)
    (hlive : ∀ t x, (source.objects.at t).live[x] = true → keep x = true)
    (hexact : ∀ x (a : Fin k), a ∈ v.analysis.ancestors[source.objects.identities.directType[x]] →
      (declaredScope v b a).exact = true → keep x = true) :
    Fits v p (pruneObservedLasso source keep hroot hpar) b := by
  let source' := pruneObservedLasso source keep hroot hpar
  have hobs := prune_observesCompletion source keep v p hroot hpar hlive
  refine ⟨⟨fit.structural.widthPositive, fit.structural.widthSmall,
      (pruneSize_le keep).trans fit.structural.capacity,
      fun i j h => (pruneEmb keep).injective (fit.structural.unique _ _ (by
        rw [← pruneObservedLasso_ids source keep hroot hpar i,
            ← pruneObservedLasso_ids source keep hroot hpar j]; exact h)),
      fun t => pruneObservedLasso_references_nodup source keep hroot hpar t (fit.structural.references t),
      fun i => by
        rw [pruneObservedLasso_directType]; exact fit.structural.ordinary (pruneEmb keep i),
      fun t i => by
        rw [pruneObservedLasso_valuesAt]; exact fit.structural.scalars t (pruneEmb keep i),
      ⟨?_, ?_⟩⟩,
    ⟨(pruneSize_le keep).trans fit.scopes.objects, ?_,
      fun t i => by
        rw [pruneObservedLasso_valuesAt]; exact fit.scopes.values t (pruneEmb keep i)⟩,
    fit.minimum, fit.maximum⟩
  · -- `StructuralCountFits.localCounts`
    intro t d c hpc x' hx'
    have hx := (hobs.head_iff t c x').mpr hx'
    have hcard :
        {y' | ((completeTrace v p source').raw
          (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore t).contains d x' y'}.ncard =
        {y | ((completeTrace v p source).raw
          (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore t).contains d
            (hobs.embedding x') y}.ncard := by
      rw [← Set.ncard_image_of_injective _ hobs.embedding.injective]
      congr 1
      ext y
      constructor
      · rintro ⟨y', hy', rfl⟩
        exact (hobs.contains_iff t d x' y').mpr hy'
      · intro hy
        have hyLive : y ∈ (completeTrace v p source).live t := hy.1.2.1
        rw [← hobs.live_image t] at hyLive
        obtain ⟨y', _, rfl⟩ := hyLive
        exact ⟨y', (hobs.contains_iff t d x' y').mp hy, rfl⟩
    rw [hcard]
    exact fit.structural.counts.localCounts t d c hpc (hobs.embedding x') hx
  · -- `StructuralCountFits.group`
    intro t d hconc x' hx'
    have hx := (hobs.head_iff t d x').mpr hx'
    have hcard :
        {y' | Clafer.Semantics.Groups.ChildObjects
          (SemanticsBridge.BehavioralStructural.interpret v.core).family
          ((completeTrace v p source').raw
            (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore t) d x' y'}.ncard =
        {y | Clafer.Semantics.Groups.ChildObjects
          (SemanticsBridge.BehavioralStructural.interpret v.core).family
          ((completeTrace v p source).raw
            (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore t) d
            (hobs.embedding x') y}.ncard := by
      rw [← Set.ncard_image_of_injective _ hobs.embedding.injective]
      congr 1
      ext y
      constructor
      · rintro ⟨y', ⟨a, hanc, c, hpar_c, hcont⟩, rfl⟩
        exact ⟨a, hanc, c, hpar_c, (hobs.contains_iff t c x' y').mpr hcont⟩
      · rintro ⟨a, hanc, c, hpar_c, hcont⟩
        have hyLive : y ∈ (completeTrace v p source).live t := hcont.1.2.1
        rw [← hobs.live_image t] at hyLive
        obtain ⟨y', _, rfl⟩ := hyLive
        exact ⟨y', ⟨a, hanc, c, hpar_c, (hobs.contains_iff t c x' y').mp hcont⟩, rfl⟩
    rw [hcard]
    exact fit.structural.counts.group t d hconc (hobs.embedding x') hx
  · -- `SourceBoundsFits.pools`
    intro a ha
    have hpool := fit.scopes.pools a ha
    have hsetEq :
        {i : Fin (pruneSize keep) |
          a ∈ v.analysis.ancestors[source'.objects.identities.directType[i]]} =
        {i : Fin (pruneSize keep) |
          a ∈ v.analysis.ancestors[source.objects.identities.directType[pruneEmb keep i]]} := by
      ext i
      simp only [Set.mem_ofPred_eq, source', pruneObservedLasso_directType]
    have hle : {i : Fin (pruneSize keep) |
        a ∈ v.analysis.ancestors[source'.objects.identities.directType[i]]}.ncard ≤
        {x : Fin o | a ∈ v.analysis.ancestors[source.objects.identities.directType[x]]}.ncard := by
      rw [hsetEq]
      exact ncard_prune_le keep
        (fun x => a ∈ v.analysis.ancestors[source.objects.identities.directType[x]])
    refine ⟨fitsInt_nat_of_le hle hpool.1, hpool.2.1, ?_⟩
    cases hex : (declaredScope v b a).exact with
    | false =>
      simp only [hex, Bool.false_eq_true, ↓reduceIte] at hpool ⊢
      exact hle.trans hpool.2.2
    | true =>
      simp only [hex, ↓reduceIte] at hpool ⊢
      have heq : {i : Fin (pruneSize keep) |
          a ∈ v.analysis.ancestors[source'.objects.identities.directType[i]]}.ncard =
          {x : Fin o | a ∈ v.analysis.ancestors[source.objects.identities.directType[x]]}.ncard := by
        rw [hsetEq]
        exact ncard_prune_eq_of_imp keep
          (fun x => a ∈ v.analysis.ancestors[source.objects.identities.directType[x]])
          (fun x hx => hexact x a hx hex)
      exact heq.trans hpool.2.2

end Prune

/-! ## Symmetry-plan pruning seed and instantiation -/

def symmetryPruneSeed (plan : List (SymmetryEntry k)) (d : Fin k) : Bool :=
  plan.any fun e => e.decl == d &&
    match e.kind with
    | .staticPartition .. => true
    | .temporalOrder _ _ pruneUnused _ => pruneUnused

def symmetryKeep (v : Validated k) (plan : List (SymmetryEntry k))
    (source : ObservedLasso k o steps) (x : Fin o) : Bool :=
  everLive source x || !(containmentSubtree v (symmetryPruneSeed plan))[source.objects.identities.directType[x]]

theorem symmetryPruneSeed_noExact (v : Validated k) (chain : Vector Bool k) (b : Bounds) :
    ∀ (nextSig : Nat) (ds : List (Fin k)) (d : Fin k),
      symmetryPruneSeed (buildSymmetryPlan v chain b nextSig ds) d = true →
      noExactInSubtree v b d = true := by
  intro nextSig ds
  induction ds generalizing nextSig with
  | nil => intro _ h; simp [buildSymmetryPlan, symmetryPruneSeed] at h
  | cons x xs ih =>
    intro d h
    simp only [buildSymmetryPlan, List.foldr_cons] at h
    cases hc : classifyDecl v chain b x with
    | none =>
      simp only [hc] at h
      exact ih nextSig d h
    | some kind =>
      simp only [hc, symmetryPruneSeed, List.any_cons, Bool.or_eq_true] at h
      rcases h with hhead | htail
      · simp only [Bool.and_eq_true, beq_iff_eq] at hhead
        rcases hhead with ⟨rfl, hk⟩
        unfold classifyDecl at hc
        split at hc
        · contradiction
        · dsimp only at hc
          split at hc
          · contradiction
          · cases hp : (v.core.structural.get x).parent with
            | none => simp [hp] at hc
            | some c =>
              simp only [hp] at hc
              split at hc
              · contradiction
              · split at hc
                · next hm =>
                  cases hc
                  split at hm
                  · next hcond =>
                    simp only [Bool.and_eq_true] at hcond
                    exact hcond.1.1.2
                  · contradiction
                · cases hc
                  simpa using hk
      · exact ih _ d htail

theorem symmetryKeep_root (v : Validated k) (p : Fin k) (plan : List (SymmetryEntry k))
    (source : ObservedLasso k o steps)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source)) :
    symmetryKeep v plan source source.objects.identities.root = true := by
  unfold symmetryKeep
  have hlive : (source.objects.at 0).live[source.objects.identities.root] = true := valid.root_live 0
  have hever : everLive source source.objects.identities.root = true :=
    (everLive_iff source _).mpr ⟨0, hlive⟩
  simp [hever]

theorem symmetryKeep_parent (v : Validated k) (p : Fin k) (plan : List (SymmetryEntry k))
    (source : ObservedLasso k o steps)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (x y : Fin o) (hpar : source.objects.identities.parent[x] = some y)
    (hkeep : symmetryKeep v plan source x = true) :
    symmetryKeep v plan source y = true := by
  unfold symmetryKeep at hkeep ⊢
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hkeep ⊢
  rcases hkeep with hever | hnotSub
  · left
    obtain ⟨t, ht⟩ := (everLive_iff source x).mp hever
    have hy : (source.objects.at t).live[y] = true :=
      valid.parent_live t (Sum.inl x) (Sum.inl y) ht ((complete_parent_object v p source x y).mpr hpar)
    exact (everLive_iff source y).mpr ⟨t, hy⟩
  · right
    cases hsub : (containmentSubtree v (symmetryPruneSeed plan))[source.objects.identities.directType[y]] with
    | false => rfl
    | true =>
      have hids := completeIdentities_restrict v p source valid.identities
      obtain ⟨q, hpar_q, hanc_q⟩ := hids.parent_typed x y hpar
      have hmem : q ∈ v.analysis.ancestors[source.objects.identities.directType[y]] :=
        SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hanc_q
      have hxSub : (containmentSubtree v (symmetryPruneSeed plan))[source.objects.identities.directType[x]] = true :=
        containmentSubtree_step v (symmetryPruneSeed plan) hsub hpar_q hmem
      rw [hnotSub] at hxSub
      cases hxSub

theorem symmetryKeep_live (v : Validated k) (plan : List (SymmetryEntry k))
    (source : ObservedLasso k o steps) (t : Nat) (x : Fin o)
    (hlive : (source.objects.at t).live[x] = true) :
    symmetryKeep v plan source x = true := by
  unfold symmetryKeep
  have hever : everLive source x = true := (everLive_iff source x).mpr ⟨t, hlive⟩
  simp [hever]

theorem symmetryKeep_exact (v : Validated k) (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k)
    (b : Bounds) (source : ObservedLasso k o steps) (x : Fin o) (a : Fin k)
    (hanc : a ∈ v.analysis.ancestors[source.objects.identities.directType[x]])
    (hex : (declaredScope v b a).exact = true) :
    symmetryKeep v (symmetryPlan v table b) source x = true := by
  unfold symmetryKeep
  simp only [Bool.or_eq_true, Bool.not_eq_true']
  right
  cases hsub : (containmentSubtree v (symmetryPruneSeed (symmetryPlan v table b)))[source.objects.identities.directType[x]] with
  | false => rfl
  | true =>
    have hfalse := containmentSubtree_noExact v b (symmetryPruneSeed (symmetryPlan v table b))
      (fun d hd => symmetryPruneSeed_noExact v (staticChainTable v table) b (k + 1) (List.finRange k) d hd)
      source.objects.identities.directType[x] a hsub hanc
    rw [hex] at hfalse
    cases hfalse

theorem symmetryKeep_everLive_of_seed (v : Validated k) (plan : List (SymmetryEntry k))
    (source : ObservedLasso k o steps) (hroot hpar)
    (i : Fin (pruneSize (symmetryKeep v plan source)))
    (hseed : symmetryPruneSeed plan
      (pruneObservedLasso source (symmetryKeep v plan source) hroot hpar).objects.identities.directType[i] = true) :
    ∃ t : Nat,
      ((pruneObservedLasso source (symmetryKeep v plan source) hroot hpar).objects.at t).live[i] = true := by
  have hk := pruneEmb_keep (symmetryKeep v plan source) i
  rw [pruneObservedLasso_directType] at hseed
  have hsub := containmentSubtree_seed v (symmetryPruneSeed plan) _ hseed
  change everLive source (pruneEmb (symmetryKeep v plan source) i) ||
    !(containmentSubtree v (symmetryPruneSeed plan))[source.objects.identities.directType[
      pruneEmb (symmetryKeep v plan source) i]] = true at hk
  rw [hsub] at hk
  simp only [decide_true, Bool.not_true, Bool.or_false] at hk
  obtain ⟨t, ht⟩ := (everLive_iff source _).mp hk
  exact ⟨t, by rw [pruneObservedLasso_at_live]; exact ht⟩

end ClaferCompiler.Correctness.Behavioral.Full
