module

public import ClaferCompiler.Backend.Alloy.Behavioral.Full.StaticFinality
public import ClaferCompiler.Correctness.Behavioral.Full.CompilerModifiers
public import ClaferCompiler.Correctness.Behavioral.Full.RepresentationScopes
public import Clafer.Behavioral.CapacityBounds

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full
open IR.Behavioral

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem schemaFor_declarations (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) :
    (schemaFor v table).declarations = (schema v).declarations := rfl

theorem schemaFor_mutableSignatures (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) :
    (schemaFor v table).mutableSignatures = (schema v).mutableSignatures := rfl

theorem staticPool_term (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) :
    (staticPool v table).Term := by
  apply union_term _ _ _ (.empty _)
  intro r hr
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
  exact .sig _

theorem staticLivenessFacts_built (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (f : Formula) (member : f ∈ staticLivenessFacts v table) : f.Built := by
  unfold staticLivenessFacts at member
  dsimp only at member
  split at member
  · have eq := List.mem_singleton.mp member
    subst f
    exact .unary .always (.equal _ _)
  · contradiction

theorem staticLivenessFacts_defined (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (s : Schema) (w : Nat) (τ : Trace) (e : Environment) (t : Nat)
    (f : Formula) (member : f ∈ staticLivenessFacts v table) : f.Defined s w τ e t := by
  unfold staticLivenessFacts at member
  dsimp only at member
  split at member
  · have eq := List.mem_singleton.mp member
    subst f
    exact fun _ _ => True.intro
  · contradiction

private theorem modifier_beq_iff (a b : Surface.Modifiers.Modifier) :
    (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem hasEffectiveModifier_iff (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (d : Fin k) (m : Surface.Modifiers.Modifier) :
    hasEffectiveModifier v table d m = true ↔
      m ∈ IR.Behavioral.Modifiers.effective v table d := by
  unfold hasEffectiveModifier
  rw [List.contains_iff_exists_mem_beq]
  constructor
  · rintro ⟨a, ha, heq⟩
    exact (modifier_beq_iff m a).mp heq ▸ ha
  · intro hm
    exact ⟨m, hm, (modifier_beq_iff m m).mpr rfl⟩

private theorem vector_getElem_ofFn_fin {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f)[i] = f i := by simp

private theorem staticChainStep_noninteger (v : IR.BehavioralStructural.Validated k)
    (hasFinal known : Vector Bool k)
    (hknown : ∀ d : Fin k, known[d] = true → integerDeclaration v d = false) :
    ∀ d : Fin k, (staticChainStep v hasFinal known)[d] = true →
      integerDeclaration v d = false := by
  intro d h
  simp only [staticChainStep, vector_getElem_ofFn_fin, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  rcases h with prev | ⟨nonint, _⟩
  · exact hknown d prev
  · exact nonint

private theorem staticChainTableLoop_noninteger (v : IR.BehavioralStructural.Validated k)
    (hasFinal : Vector Bool k) :
    ∀ n (known : Vector Bool k),
      (∀ d : Fin k, known[d] = true → integerDeclaration v d = false) →
      ∀ d : Fin k, (staticChainTableLoop v hasFinal n known)[d] = true →
        integerDeclaration v d = false
  | 0, _, hknown, d, h => hknown d h
  | n + 1, known, hknown, d, h => by
    unfold staticChainTableLoop at h
    dsimp only at h
    split at h
    · exact hknown d h
    · exact staticChainTableLoop_noninteger v hasFinal n _
        (staticChainStep_noninteger v hasFinal known hknown) d h

theorem staticChain_noninteger (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (h : staticChain v table d = true) : integerDeclaration v d = false :=
  staticChainTableLoop_noninteger v _ k (Vector.replicate k false)
    (fun _ h0 => by simp at h0) d h

-- [proof->req~compiler-full-behavioral-correctness~1]
private theorem staticChainStep_sound (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (hasFinal known : Vector Bool k)
    (hfinal : ∀ d : Fin k, hasFinal[d] = true → hasEffectiveModifier v table d .final = true)
    (hknown : ∀ d : Fin k, known[d] = true →
      Clafer.Behavioral.CapacityBounds.StaticFinalChain
        (SemanticsBridge.BehavioralStructural.interpret v.core)
        (SemanticsBridge.Behavioral.Modifiers.declared table) d) :
    ∀ d : Fin k, (staticChainStep v hasFinal known)[d] = true →
      Clafer.Behavioral.CapacityBounds.StaticFinalChain
        (SemanticsBridge.BehavioralStructural.interpret v.core)
        (SemanticsBridge.Behavioral.Modifiers.declared table) d := by
  intro d h
  simp only [staticChainStep, vector_getElem_ofFn_fin, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with prev | ⟨_, cases⟩
  · exact hknown d prev
  · rcases cases with (hroot | hchild) | ⟨_, habs⟩
    · have eq : d = v.core.structural.root := beq_iff_eq.mp hroot
      subst eq
      exact .root
    · cases hpar : (v.core.structural.get d).parent with
      | none => simp [hpar] at hchild
      | some q =>
        simp only [hpar, Bool.and_eq_true] at hchild
        have hfin : Clafer.Behavioral.Modifiers.Effective
            (SemanticsBridge.BehavioralStructural.interpret v.core).family
            (SemanticsBridge.Behavioral.Modifiers.declared table) d .final :=
          (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .final).mp
            ((hasEffectiveModifier_iff v table d .final).mp (hfinal d hchild.1))
        exact .concrete hfin hpar (hknown q hchild.2)
    · apply Clafer.Behavioral.CapacityBounds.StaticFinalChain.abstract
      intro a hanc hconc
      have row := List.all_eq_true.mp habs a (List.mem_finRange a)
      have hmem : d ∈ v.analysis.ancestors[a] :=
        SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hanc
      have hcont : v.analysis.ancestors[a].contains d = true := List.contains_iff_mem.mpr hmem
      simp only [hcont, Bool.not_true, Bool.false_or] at row
      have hconc' : v.core.authoredAbstract[a] = false := hconc
      simp only [hconc', Bool.false_or] at row
      exact hknown a row

private theorem staticChainTableLoop_sound (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (hasFinal : Vector Bool k)
    (hfinal : ∀ d : Fin k, hasFinal[d] = true → hasEffectiveModifier v table d .final = true) :
    ∀ n (known : Vector Bool k),
      (∀ d : Fin k, known[d] = true →
        Clafer.Behavioral.CapacityBounds.StaticFinalChain
          (SemanticsBridge.BehavioralStructural.interpret v.core)
          (SemanticsBridge.Behavioral.Modifiers.declared table) d) →
      ∀ d : Fin k, (staticChainTableLoop v hasFinal n known)[d] = true →
        Clafer.Behavioral.CapacityBounds.StaticFinalChain
          (SemanticsBridge.BehavioralStructural.interpret v.core)
          (SemanticsBridge.Behavioral.Modifiers.declared table) d
  | 0, _, hknown, d, h => hknown d h
  | n + 1, known, hknown, d, h => by
    unfold staticChainTableLoop at h
    dsimp only at h
    split at h
    · exact hknown d h
    · exact staticChainTableLoop_sound v table hasFinal hfinal n _
        (staticChainStep_sound v table hasFinal known hfinal hknown) d h

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Executable static finality detection implies the upstream `StaticFinalChain`
inductive predicate. -/
theorem staticChain_sound (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (h : staticChain v table d = true) :
    Clafer.Behavioral.CapacityBounds.StaticFinalChain
      (SemanticsBridge.BehavioralStructural.interpret v.core)
      (SemanticsBridge.Behavioral.Modifiers.declared table) d :=
  staticChainTableLoop_sound v table
    (Vector.ofFn fun d => hasEffectiveModifier v table d .final)
    (fun d hd => by simpa using hd)
    k (Vector.replicate k false) (fun _ h0 => by simp at h0) d h

theorem compiledModifierExpansions_subset (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (m : Surface.Modifiers.Modifier)
    (item : Surface.Modifiers.Placement k × Expression.Formula k 0)
    (h : item ∈ compiledModifierExpansions v table d m) :
    item ∈ modifierExpansions d m := by
  cases m with
  | initial => exact h
  | final =>
    simp only [compiledModifierExpansions, compiledModifierExpansionsWith, List.mem_append] at h
    rcases h with h1 | h2
    · split at h1
      · contradiction
      · simp only [List.mem_singleton] at h1
        subst item
        simp [modifierExpansions]
    · split at h2
      · contradiction
      · simp only [List.mem_singleton] at h2
        subst item
        simp [modifierExpansions]
  | finalref =>
    simp only [compiledModifierExpansions, compiledModifierExpansionsWith] at h
    split at h
    · contradiction
    · exact h
  | finaltarget => exact h

theorem compiledObligations_subset (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (item : Surface.Modifiers.Placement k × Expression.Formula k 0)
    (h : item ∈ compiledObligations v table) :
    item ∈ IR.Behavioral.ModifierLowering.obligations v table := by
  obtain ⟨d, hd, h1⟩ := List.mem_flatMap.mp h
  obtain ⟨m, hm, h2⟩ := List.mem_flatMap.mp h1
  exact List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr
    ⟨m, hm, compiledModifierExpansions_subset v table d m item h2⟩⟩

theorem referenceOwner_self_of_target (v : IR.BehavioralStructural.Validated k) (d c : Fin k)
    (ht : (v.core.structural.get d).reference.target = some c) :
    v.analysis.referenceOwners[d] = some d := by
  have h := v.checked.2.1.2 d
  cases hr : (v.core.structural.get d).reference with
  | basic => simp [hr, IR.Structural.Reference.target] at ht
  | set _ => simpa [hr] using h
  | bag _ => simpa [hr] using h

private theorem staticPool_meaning {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (w : Nat) (e : Environment) (t : Nat) :
    Relations.Unary rep.label
      {x : Fin o | isStaticConcreteWith v (staticChainTable v table)
        source.objects.identities.directType[x] = true}
      ((staticPool v table).eval (schema v) w target.unfold e t) := by
  intro row
  unfold staticPool staticPoolWith union
  rw [union_rows _ (by
    intro r hr
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
    exact .sig _) _ (.empty _)]
  have empty : (Rel.empty .unary).eval (schema v) w target.unfold e t = [] := rfl
  rw [empty]
  simp only [List.not_mem_nil, false_or, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨r, ⟨d, hsc, rfl⟩, hr⟩
    obtain ⟨x, hx, rfl⟩ := (rep.direct_meaning w e t d row).mp hr
    change source.objects.identities.directType[x] = d at hx
    subst d
    exact ⟨x, hsc, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨directPool source.objects.identities.directType[x],
      ⟨source.objects.identities.directType[x], hx, rfl⟩,
      (rep.direct_meaning w e t _ _).mpr ⟨x, rfl, rfl⟩⟩

private theorem completeTrace_live_iff {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (p : Fin k) (t : Nat) (x : Fin o) :
    Sum.inl x ∈ (completeTrace v p source).live t ↔
      [rep.label source.objects.identities.root, rep.label x] ∈
        (target.unfold.state t).fields[1]?.getD [] := by
  rw [rep.lives t]
  change (source.objects.at t).live[x] = true ↔ _
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, heq⟩
    have hxy : x = y := rep.label_injective (by simpa [TraceRep.label] using (List.cons.inj (List.cons.inj heq).2).1)
    exact hxy ▸ hy

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem TraceRep.static_live_invariant {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (p : Fin k) (w : Nat)
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (decl : target.unfold.Declarations (schemaFor v table))
    (liveness : ∀ f ∈ staticLivenessFacts v table, f.Holds (schema v) w target.unfold [] 0)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (d : Fin k) (hd : staticChain v table d = true)
    (t : Nat) (x : Completion o)
    (hanc : (Sets.model v).Ancestor ((completeTrace v p source).identities.directType x) d) :
    x ∈ (completeTrace v p source).live t ↔ x ∈ (completeTrace v p source).live (t + 1) := by
  cases x with
  | inr z => exact Iff.rfl
  | inl x =>
    cases hAll : allStatic v table with
    | true =>
      have hmut : (schemaFor v table).mutableFields[1]? = some false := by
        simpa [schemaFor, allStatic] using hAll
      have h1 := decl.2.2.2.1 1 hmut t [rep.label source.objects.identities.root, rep.label x]
      have h2 := decl.2.2.2.1 1 hmut (t + 1) [rep.label source.objects.identities.root, rep.label x]
      rw [completeTrace_live_iff rep p t x, completeTrace_live_iff rep p (t + 1) x]
      exact h1.trans h2.symm
    | false =>
      let c := source.objects.identities.directType[x]
      by_cases hroot : c = v.core.structural.root
      · have hancRoot : (Sets.model v).Ancestor
            ((completeTrace v p source).identities.directType (Sum.inl x))
            v.core.structural.root := by
          change (Sets.model v).Ancestor c v.core.structural.root
          rw [hroot]
          exact Relation.ReflTransGen.refl
        constructor
        · intro ht
          have heq : Sum.inl x = (completeTrace v p source).identities.root :=
            ((valid.states t).root_head (Sum.inl x)).mp ⟨ht, hancRoot⟩
          rw [heq]
          exact valid.root_live (t + 1)
        · intro ht1
          have heq : Sum.inl x = (completeTrace v p source).identities.root :=
            ((valid.states (t + 1)).root_head (Sum.inl x)).mp ⟨ht1, hancRoot⟩
          rw [heq]
          exact valid.root_live t
      · have hancMem : d ∈ v.analysis.ancestors[c] :=
          SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hanc
        have hconc : v.core.authoredAbstract[c] = false := valid.identities.concrete (Sum.inl x)
        have hord : integerDeclaration v c = false := ordinary x
        have hinPool : isStaticConcreteWith v (staticChainTable v table) c = true := by
          unfold isStaticConcreteWith
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
          refine ⟨⟨⟨hroot, hconc⟩, hord⟩, List.any_eq_true.mpr ⟨d, hancMem, hd⟩⟩
        have hnonroot : hasNonRootStaticWith v (staticChainTable v table) = true := by
          unfold hasNonRootStaticWith
          exact List.any_eq_true.mpr ⟨c, List.mem_finRange c, hinPool⟩
        have hAll' : allStaticWith v (staticChainTable v table) = false := hAll
        have hmem : Formula.unary .always
            (.equal (.inter (staticPool v table) (live v))
              (.inter (staticPool v table) (.prime (live v)))) ∈ staticLivenessFacts v table := by
          simp [staticLivenessFacts, staticPool, hAll', hnonroot]
        have halw := liveness _ hmem
        have heq_t : (Formula.equal (.inter (staticPool v table) (live v))
            (.inter (staticPool v table) (.prime (live v)))).Holds
            (schema v) w target.unfold [] t :=
          (always_holds (.equal _ _)).mp halw t (Nat.zero_le t)
        have hrow := heq_t [.object (rep.label x)]
        have hpool_t := staticPool_meaning rep table w [] t
        have hlive_t1 : Relations.Unary rep.label {y : Fin o | (source.objects.at (t + 1)).live[y] = true}
            ((Rel.prime (live v)).eval (schema v) w target.unfold [] t) := by
          rw [prime_eval]
          exact rep.live_meaning w [] (t + 1)
        have hinter_t := Relations.unary_inter rep.label_injective
          (staticPool_term v table) (live_term v) hpool_t (rep.live_meaning w [] t)
        have hinter_t1 := Relations.unary_inter rep.label_injective
          (staticPool_term v table) (.prime (live_term v)) hpool_t hlive_t1
        rw [hinter_t, hinter_t1] at hrow
        have hlive_iff : (source.objects.at t).live[x] = true ↔
            (source.objects.at (t + 1)).live[x] = true := by
          constructor
          · intro ht
            obtain ⟨y, ⟨_, hy⟩, hyeq⟩ := hrow.mp ⟨x, ⟨hinPool, ht⟩, rfl⟩
            have : x = y := rep.label_injective (by simpa using hyeq)
            exact this ▸ hy
          · intro ht1
            obtain ⟨y, ⟨_, hy⟩, hyeq⟩ := hrow.mpr ⟨x, ⟨hinPool, ht1⟩, rfl⟩
            have : x = y := rep.label_injective (by simpa using hyeq)
            exact this ▸ hy
        exact hlive_iff

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem TraceRep.staticFinalHeads_sound {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (p : Fin k) (w : Nat)
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (decl : target.unfold.Declarations (schemaFor v table))
    (liveness : ∀ f ∈ staticLivenessFacts v table, f.Holds (schema v) w target.unfold [] 0)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (d : Fin k) (hd : staticFinalHeads v table d = true) :
    Clafer.Behavioral.Modifiers.FinalHeads
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source) d := by
  intro parent
  rw [Clafer.Behavioral.Modifiers.stable_iff_adjacent]
  intro t hpt hpt1
  ext x
  simp only [Clafer.Behavioral.ReferenceObservation.heads,
    Clafer.Behavioral.Structural.current, Clafer.Behavioral.Trace.raw,
    Clafer.Behavioral.Trace.ParentAt]
  constructor
  · rintro ⟨⟨_, hxt, hpar⟩, hanc, hne⟩
    exact ⟨⟨hpt1, (rep.static_live_invariant table p w ordinary decl liveness valid d hd t x hanc).mp hxt, hpar⟩,
      hanc, hne⟩
  · rintro ⟨⟨_, hxt1, hpar⟩, hanc, hne⟩
    exact ⟨⟨hpt, (rep.static_live_invariant table p w ordinary decl liveness valid d hd t x hanc).mpr hxt1, hpar⟩,
      hanc, hne⟩

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem TraceRep.staticFinalRef_sound {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (p : Fin k) (primitive : (v.core.structural.get p).origin = .integer)
    (decl : target.unfold.Declarations (schemaFor v table))
    (d : Fin k) (hd : staticFinalRef v table d = true) :
    Clafer.Behavioral.Modifiers.FinalRef
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source) d := by
  intro x hanc
  rw [Clafer.Behavioral.Modifiers.stable_iff_adjacent]
  intro t hxt hxt1
  ext y
  cases hown : v.analysis.referenceOwners[d] with
  | none =>
    simp only [Set.mem_ofPred_eq, Clafer.Behavioral.Structural.current,
      Clafer.Behavioral.Structural.observed, Clafer.Behavioral.Trace.raw]
    have hempty : ∀ u, ¬ Clafer.Behavioral.InheritedReference.deref
        (SemanticsBridge.BehavioralStructural.interpret v.core).family
        ((completeTrace v p source).raw (Sets.model v) u) d x y := by
      intro u ⟨owner, howner, _, _⟩
      have found := SemanticsBridge.BehavioralStructural.owner_complete v.checked.2.1 howner
      rw [hown] at found
      contradiction
    exact ⟨fun h => (hempty t h).elim, fun h => (hempty (t + 1) h).elim⟩
  | some owner =>
    have hsf : staticRefField v table owner = true := by
      simpa [staticFinalRef, staticFinalRefWith, staticRefField, hown] using hd
    have howner := SemanticsBridge.BehavioralStructural.owner_sound
      v.checked.2.1 v.checked.1.2.2.2.2.1 hown
    simp only [Set.mem_ofPred_eq, Clafer.Behavioral.Structural.current,
      Clafer.Behavioral.Structural.observed, Clafer.Behavioral.Trace.raw]
    rw [Clafer.Behavioral.InheritedReference.deref_owner howner,
      Clafer.Behavioral.InheritedReference.deref_owner howner]
    simp only [Set.mem_ofPred_eq, hxt, hxt1, hanc, and_self, true_and]
    have hnonint_target : (v.core.structural.get owner).reference.target ≠ some p := by
      unfold staticRefField staticRefFieldWith at hsf
      simp only [Bool.and_eq_true] at hsf
      cases ht : (v.core.structural.get owner).reference.target with
      | none => simp [ht] at hsf
      | some c =>
        simp only [ht, Bool.not_eq_true'] at hsf
        intro heq
        have hcp : c = p := Option.some.inj heq
        subst c
        have hi := (integerDeclaration_eq v p primitive p).mpr rfl
        rw [hsf.2] at hi
        contradiction
    have hmut : (schemaFor v table).mutableFields[2 + owner.val]? = some false := by
      simpa [schemaFor, staticRefField, Nat.add_comm 2, owner.isLt] using hsf
    have ref_iff (u : Nat) (x₀ y₀ : Fin o) :
        (owner, x₀, y₀) ∈ (source.objects.at u).references ↔
          [rep.label x₀, rep.label y₀] ∈ (target.unfold.state u).fields[2 + owner.val]?.getD [] := by
      rw [rep.references u owner]
      constructor
      · intro h; exact ⟨x₀, y₀, h, rfl⟩
      · rintro ⟨a, b, hab, heq⟩
        have ha : x₀ = a := rep.label_injective (by simpa [TraceRep.label] using (List.cons.inj heq).1)
        have hb : y₀ = b := rep.label_injective (by simpa [TraceRep.label] using (List.cons.inj (List.cons.inj heq).2).1)
        exact ha ▸ hb ▸ hab
    cases x with
    | inr z =>
      exact ⟨fun h => (completeDeref_integer_source v p source t owner z y h).elim,
        fun h => (completeDeref_integer_source v p source (t + 1) owner z y h).elim⟩
    | inl x =>
      cases y with
      | inr z =>
        constructor <;> intro h <;> exact (hnonint_target h.1).elim
      | inl y =>
        change (owner, x, y) ∈ (source.objects.at t).references ↔
          (owner, x, y) ∈ (source.objects.at (t + 1)).references
        rw [ref_iff t x y, ref_iff (t + 1) x y]
        have h1 := decl.2.2.2.1 (2 + owner.val) hmut t [rep.label x, rep.label y]
        have h2 := decl.2.2.2.1 (2 + owner.val) hmut (t + 1) [rep.label x, rep.label y]
        exact h1.trans h2.symm

private theorem sourceModifierItem_iff_attached (v : IR.BehavioralStructural.Validated k)
    (p : Fin k) (source : ObservedLasso k o steps)
    (where_ : Surface.Modifiers.Placement k)
    (item : Expression.Formula k 0) (core : IR.Behavioral.Formula k 0)
    (agrees : ∀ x t,
      (SemanticsBridge.Behavioral.Expression.formula (Sets.model v)
        (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
          (completeTrace v p source)) completeIntegers item).Satisfies
        (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
          (completeTrace v p source)) SemanticsBridge.Behavioral.Expression.observation true (.closed x) t ↔
      (SemanticsBridge.Behavioral.formula core).denote
        (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
          (completeTrace v p source))
        (.sets (Sets.model v)
          (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
            (completeTrace v p source))) true (.closed x) t) :
    SourceModifierItem v p source (where_, item) ↔
      (SemanticsBridge.Behavioral.formula core).Attached (completeTrace v p source)
        (.sets (Sets.model v)
          (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
            (completeTrace v p source)))
        ((SemanticsBridge.Behavioral.Surface.Modifiers.placement where_).contexts
          (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source)) := by
  unfold SourceModifierItem Clafer.Behavioral.Formula.PartialAttached Clafer.Behavioral.Formula.Attached
  apply forall_congr'
  intro t
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply imp_congr_right
  intro _
  exact (agrees x t).trans (observed_formula_denote _ _ _ _ _ _ _)

private theorem sourceModifierItem_initial (v : IR.BehavioralStructural.Validated k)
    (p : Fin k) (source : ObservedLasso k o steps) (d : Fin k) :
    SourceModifierItem v p source (.parents d, modifierInitial d) ↔
      Clafer.Behavioral.Modifiers.Initial
        (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source) d := by
  refine (sourceModifierItem_iff_attached v p source (.parents d) (modifierInitial d)
    (Surface.Modifiers.initialExpansion d) (fun x t =>
      ModifierExpansions.initial_agrees (Sets.model v) _ completeIntegers d (.closed x) t)).trans ?_
  exact Clafer.Behavioral.Modifiers.initial_agrees _ _ d

private theorem sourceModifierItem_finalHeads (v : IR.BehavioralStructural.Validated k)
    (p : Fin k) (source : ObservedLasso k o steps)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (d : Fin k) :
    SourceModifierItem v p source
        (.all, modifierStable (modifierView d (.heads d)) (modifierView d (.heads d))) ↔
      Clafer.Behavioral.Modifiers.FinalHeads
        (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source) d := by
  refine (sourceModifierItem_iff_attached v p source .all
    (modifierStable (modifierView d (.heads d)) (modifierView d (.heads d)))
    (Surface.Modifiers.stabilityExpansion (.heads d)) (fun x t =>
      ModifierExpansions.stable_agrees (Sets.model v) _ completeIntegers d (.heads d) (.closed x) t)).trans ?_
  exact Clafer.Behavioral.Modifiers.finalHeads_agrees _ _ valid d

private theorem sourceModifierItem_finalRef (v : IR.BehavioralStructural.Validated k)
    (p : Fin k) (source : ObservedLasso k o steps)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (d : Fin k) :
    SourceModifierItem v p source
        (.heads d, modifierStable (modifierView d (.reference d)) (modifierView d (.reference d))) ↔
      Clafer.Behavioral.Modifiers.FinalRef
        (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source) d := by
  refine (sourceModifierItem_iff_attached v p source (.heads d)
    (modifierStable (modifierView d (.reference d)) (modifierView d (.reference d)))
    (Surface.Modifiers.stabilityExpansion (.reference d)) (fun x t =>
      ModifierExpansions.stable_agrees (Sets.model v) _ completeIntegers d (.reference d) (.closed x) t)).trans ?_
  exact Clafer.Behavioral.Modifiers.finalRef_agrees _ _ valid d

private theorem sourceModifierItem_finalTarget (v : IR.BehavioralStructural.Validated k)
    (p : Fin k) (source : ObservedLasso k o steps)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (d : Fin k) :
    SourceModifierItem v p source
        (.all, modifierStable (modifierView d (.targets d)) (modifierView d (.targets d))) ↔
      Clafer.Behavioral.Modifiers.FinalTarget
        (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source) d := by
  refine (sourceModifierItem_iff_attached v p source .all
    (modifierStable (modifierView d (.targets d)) (modifierView d (.targets d)))
    (Surface.Modifiers.stabilityExpansion (.targets d)) (fun x t =>
      ModifierExpansions.stable_agrees (Sets.model v) _ completeIntegers d (.targets d) (.closed x) t)).trans ?_
  exact Clafer.Behavioral.Modifiers.finalTarget_agrees _ _ valid d

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem TraceRep.compiled_modifiers_items {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (b : Bounds) (fuel : Nat)
    (p : Fin k) (primitive : (v.core.structural.get p).origin = .integer)
    (capacity : o ≤ b.objects) (shape : PrimitiveShape v)
    (model : Expressions.ModelRows v (estimates v b) (schema v) target.unfold
      (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
        (completeTrace v p source)) rep.labels)
    (facts : ∀ t f, f ∈ stateFacts v → f.Holds (schema v) b.bitwidth target.unfold [] t)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (primitiveMetadata : ∀ d, integerDeclaration v d = true →
      IR.Behavioral.Modifiers.effective v table d = [])
    (results : List Formula)
    (success : (compiledObligations v table).mapM
        (fun item => attached v b fuel (placement v item.1) item.2) = .ok results) :
    (∀ f ∈ results, f.Holds (schema v) b.bitwidth target.unfold [] 0) ↔
      ∀ item ∈ compiledObligations v table, SourceModifierItem v p source item := by
  have paired := Expressions.mapM_ok _ _ _ success
  apply paired_forall_mem paired
  intro item itemMember result success
  obtain ⟨d, _, declaration⟩ := List.mem_flatMap.mp itemMember
  obtain ⟨modifier, hm, member⟩ := List.mem_flatMap.mp declaration
  have fullMember := compiledModifierExpansions_subset v table d modifier item member
  have ordinaryD : integerDeclaration v d = false := by
    cases h : integerDeclaration v d with
    | false => rfl
    | true => simp [primitiveMetadata d h] at hm
  have ordinary : OrdinaryPlacement v item.1 := by
    cases modifier <;> simp only [modifierExpansions, List.mem_cons, List.not_mem_nil, or_false] at fullMember
    · subst item; trivial
    · rcases fullMember with rfl | rfl
      · trivial
      · exact ordinaryD
    · subst item; exact ordinaryD
    · subst item; trivial
  exact rep.modifier_item_source b fuel p primitive capacity shape model facts
    d modifier item fullMember ordinary result success

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Soundness of optimized modifier lowering: the static schema, optional
liveness invariant and remaining compiled modifier obligations together imply
the full upstream `Clafer.Behavioral.Modifiers.Holds` contract. -/
theorem TraceRep.compiled_modifiers_sound {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (b : Bounds) (fuel : Nat)
    (p : Fin k) (primitive : (v.core.structural.get p).origin = .integer)
    (capacity : o ≤ b.objects) (shape : PrimitiveShape v)
    (model : Expressions.ModelRows v (estimates v b) (schema v) target.unfold
      (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
        (completeTrace v p source)) rep.labels)
    (facts : ∀ t f, f ∈ stateFacts v → f.Holds (schema v) b.bitwidth target.unfold [] t)
    (valid : Clafer.Behavioral.Structural.Valid (SemanticsBridge.BehavioralStructural.interpret v.core)
      (completeTrace v p source))
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (decl : target.unfold.Declarations (schemaFor v table))
    (liveness : ∀ f ∈ staticLivenessFacts v table, f.Holds (schema v) b.bitwidth target.unfold [] 0)
    (primitiveMetadata : ∀ d, integerDeclaration v d = true →
      IR.Behavioral.Modifiers.effective v table d = [])
    (results : List Formula)
    (success : (compiledObligations v table).mapM
        (fun item => attached v b fuel (placement v item.1) item.2) = .ok results)
    (holds : ∀ f ∈ results, f.Holds (schema v) b.bitwidth target.unfold [] 0) :
    Clafer.Behavioral.Modifiers.Holds (SemanticsBridge.BehavioralStructural.interpret v.core)
      (completeTrace v p source) (SemanticsBridge.Behavioral.Modifiers.declared table) := by
  have items := (rep.compiled_modifiers_items b fuel p primitive capacity shape model facts table
    primitiveMetadata results success).mp holds
  have itemMem : ∀ d m item, m ∈ IR.Behavioral.Modifiers.effective v table d →
      item ∈ compiledModifierExpansions v table d m → SourceModifierItem v p source item := by
    intro d m item hm hi
    exact items item (List.mem_flatMap.mpr ⟨d, List.mem_finRange d,
      List.mem_flatMap.mpr ⟨m, hm, hi⟩⟩)
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heff
    have hm := (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .initial).mpr heff
    exact (sourceModifierItem_initial v p source d).mp
      (itemMem d .initial _ hm (by simp [compiledModifierExpansions, compiledModifierExpansionsWith]))
  · intro heff
    have hm := (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .final).mpr heff
    constructor
    · cases hs : staticFinalHeads v table d with
      | true => exact rep.staticFinalHeads_sound table p b.bitwidth ordinary decl liveness valid d hs
      | false =>
        have hs' : (staticChainTable v table)[d] = false := hs
        exact (sourceModifierItem_finalHeads v p source valid d).mp
          (itemMem d .final _ hm (by simp [compiledModifierExpansions, compiledModifierExpansionsWith, hs']))
    · cases hs : staticFinalRef v table d with
      | true => exact rep.staticFinalRef_sound table p primitive decl d hs
      | false =>
        have hs' : staticFinalRefWith v table (staticChainTable v table) d = false := hs
        exact (sourceModifierItem_finalRef v p source valid d).mp
          (itemMem d .final _ hm (by simp [compiledModifierExpansions, compiledModifierExpansionsWith, hs']))
  · intro heff
    have hm := (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .finalref).mpr heff
    cases hs : staticFinalRef v table d with
    | true => exact rep.staticFinalRef_sound table p primitive decl d hs
    | false =>
      have hs' : staticFinalRefWith v table (staticChainTable v table) d = false := hs
      exact (sourceModifierItem_finalRef v p source valid d).mp
        (itemMem d .finalref _ hm (by simp [compiledModifierExpansions, compiledModifierExpansionsWith, hs']))
  · intro heff
    have hm := (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .finaltarget).mpr heff
    exact (sourceModifierItem_finalTarget v p source valid d).mp
      (itemMem d .finaltarget _ hm (by simp [compiledModifierExpansions, compiledModifierExpansionsWith]))

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Completeness of optimized modifier lowering: every remaining compiled
obligation is a member of the full unoptimized expansion. -/
theorem TraceRep.compiled_modifiers_complete {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (b : Bounds) (fuel : Nat)
    (p : Fin k) (primitive : (v.core.structural.get p).origin = .integer)
    (capacity : o ≤ b.objects) (shape : PrimitiveShape v)
    (model : Expressions.ModelRows v (estimates v b) (schema v) target.unfold
      (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
        (completeTrace v p source)) rep.labels)
    (facts : ∀ t f, f ∈ stateFacts v → f.Holds (schema v) b.bitwidth target.unfold [] t)
    (valid : Clafer.Behavioral.Structural.Valid (SemanticsBridge.BehavioralStructural.interpret v.core)
      (completeTrace v p source))
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (primitiveMetadata : ∀ d, integerDeclaration v d = true →
      IR.Behavioral.Modifiers.effective v table d = [])
    (results : List Formula)
    (success : (compiledObligations v table).mapM
        (fun item => attached v b fuel (placement v item.1) item.2) = .ok results)
    (sourceModifiers : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core)
      (completeTrace v p source) (SemanticsBridge.Behavioral.Modifiers.declared table)) :
    ∀ f ∈ results, f.Holds (schema v) b.bitwidth target.unfold [] 0 := by
  have allItems := (modifierExpansions_source v table completeIntegers
    (completeTrace v p source) valid).mpr sourceModifiers
  exact (rep.compiled_modifiers_items b fuel p primitive capacity shape model facts table
    primitiveMetadata results success).mpr
    (fun item hm => allItems item (compiledObligations_subset v table item hm))

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Completeness of `schemaFor` declarations for an encoded source witness.
Uses upstream `CapacityBounds.staticFinalChain_always_live` to discharge both
static liveness (`allStatic`) and static reference fields (`staticRefField`). -/
theorem encode_declarations_schemaFor (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (p : Fin k)
    (source : ObservedLasso k o steps)
    (base : (encode source).unfold.Declarations (schema v))
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source)
      (SemanticsBridge.Behavioral.Modifiers.declared table)) :
    (encode source).unfold.Declarations (schemaFor v table) := by
  refine ⟨base.1, base.2.1, base.2.2.1, ?_, base.2.2.2.2⟩
  intro i hi t row
  match i with
  | 0 => exact base.2.2.2.1 0 rfl t row
  | 1 =>
    have hAll : allStatic v table = true := by
      simpa [schemaFor, allStatic] using hi
    have hlive_eq (x : Fin o) :
        (source.objects.at t).live[x] = (source.objects.at 0).live[x] := by
      let d := source.objects.identities.directType[x]
      have hrow := List.all_eq_true.mp hAll d (List.mem_finRange d)
      have hconc : v.core.authoredAbstract[d] = false := valid.identities.concrete (Sum.inl x)
      have hord : integerDeclaration v d = false := ordinary x
      simp only [d, hconc, hord, Bool.false_or] at hrow
      obtain ⟨c, hcAnc, hcStatic⟩ := List.any_eq_true.mp hrow
      have hanc : (Sets.model v).Ancestor d c :=
        SemanticsBridge.BehavioralStructural.ancestor_sound v.checked.2.1 v.checked.1.2.2.2.2.1 hcAnc
      have hchain := staticChain_sound v table c hcStatic
      have halways := Clafer.Behavioral.CapacityBounds.staticFinalChain_always_live
        (SemanticsBridge.BehavioralStructural.interpret v.core)
        (completeTrace v p source)
        (SemanticsBridge.Behavioral.Modifiers.declared table) valid hmod hchain (Sum.inl x) hanc
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun ht => halways ⟨t, ht⟩ 0, fun h0 => halways ⟨0, h0⟩ t⟩
    have hstate (u : Nat) : ((encode source).unfold.state u).fields[1]?.getD [] =
        ((List.finRange o).filter fun x => (source.objects.at u).live[x]).map
          (fun x => [source.objects.identities.ids[source.objects.identities.root],
            source.objects.identities.ids[x]]) := by
      simp [encode_unfold, encodeState]
    rw [hstate t, hstate 0]
    simp only [hlive_eq]
  | n + 2 =>
    have hlt : n < k := by
      by_contra hge
      have hnone : ((List.finRange k).map fun d =>
          !staticRefFieldWith v table (staticChainTable v table) d)[n]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [schemaFor, hnone] at hi
    let d : Fin k := ⟨n, hlt⟩
    have hsf : staticRefField v table d = true := by
      simpa [schemaFor, staticRefField, d, hlt] using hi
    have hsc : staticChain v table d = true := by
      unfold staticRefField staticRefFieldWith at hsf
      simp only [Bool.and_eq_true] at hsf
      exact hsf.1.1
    have hfinRef : Clafer.Behavioral.Modifiers.FinalRef
        (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source) d := by
      unfold staticRefField staticRefFieldWith at hsf
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hsf
      rcases hsf.1.2 with hf | hfr
      · exact ((hmod d).2.1 ((SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .final).mp
          ((hasEffectiveModifier_iff v table d .final).mp hf))).2
      · exact (hmod d).2.2.1 ((SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .finalref).mp
          ((hasEffectiveModifier_iff v table d .finalref).mp hfr))
    have howner : Clafer.Behavioral.InheritedReference.Owner
        (SemanticsBridge.BehavioralStructural.interpret v.core).family d d := by
      unfold staticRefField staticRefFieldWith at hsf
      simp only [Bool.and_eq_true] at hsf
      cases ht : (v.core.structural.get d).reference.target with
      | none => simp [ht] at hsf
      | some c =>
        exact SemanticsBridge.BehavioralStructural.owner_sound
          v.checked.2.1 v.checked.1.2.2.2.2.1 (referenceOwner_self_of_target v d c ht)
    have hchain := staticChain_sound v table d hsc
    have href_iff (x y : Fin o) :
        (d, x, y) ∈ (source.objects.at t).references ↔
        (d, x, y) ∈ (source.objects.at 0).references := by
      have transfer : ∀ u w, (d, x, y) ∈ (source.objects.at u).references →
          (d, x, y) ∈ (source.objects.at w).references := by
        intro u w hu
        have htyped := (valid.states u).typed.2 d (Sum.inl x) (Sum.inl y) hu
        have hx_head : Sum.inl x ∈ ((completeTrace v p source).raw (Sets.model v) u).head d := htyped.1
        have hx_all : ∀ j, Sum.inl x ∈ (completeTrace v p source).live j :=
          Clafer.Behavioral.CapacityBounds.staticFinalChain_always_live
            (SemanticsBridge.BehavioralStructural.interpret v.core)
            (completeTrace v p source)
            (SemanticsBridge.Behavioral.Modifiers.declared table) valid hmod hchain
            (Sum.inl x) hx_head.2 ⟨u, hx_head.1⟩
        have hstab := hfinRef (Sum.inl x) hx_head.2
        have h0_eq : ∀ j,
            {z | (Clafer.Behavioral.Structural.current
              (SemanticsBridge.BehavioralStructural.interpret v.core)
              (completeTrace v p source) 0).deref d (Sum.inl x) z} =
            {z | (Clafer.Behavioral.Structural.current
              (SemanticsBridge.BehavioralStructural.interpret v.core)
              (completeTrace v p source) j).deref d (Sum.inl x) z} :=
          fun j => hstab 0 j (Nat.zero_le j) (fun j' _ _ => hx_all j')
        have hmem_u : Sum.inl y ∈ {z | (Clafer.Behavioral.Structural.current
            (SemanticsBridge.BehavioralStructural.interpret v.core)
            (completeTrace v p source) u).deref d (Sum.inl x) z} := by
          simp only [Set.mem_ofPred_eq, Clafer.Behavioral.Structural.current,
            Clafer.Behavioral.Structural.observed, Clafer.Behavioral.Trace.raw]
          rw [Clafer.Behavioral.InheritedReference.deref_owner howner]
          exact ⟨hx_head, hu⟩
        have hmem_w : Sum.inl y ∈ {z | (Clafer.Behavioral.Structural.current
            (SemanticsBridge.BehavioralStructural.interpret v.core)
            (completeTrace v p source) w).deref d (Sum.inl x) z} := by
          rw [← h0_eq w, h0_eq u]
          exact hmem_u
        simp only [Set.mem_ofPred_eq, Clafer.Behavioral.Structural.current,
          Clafer.Behavioral.Structural.observed, Clafer.Behavioral.Trace.raw] at hmem_w
        rw [Clafer.Behavioral.InheritedReference.deref_owner howner] at hmem_w
        exact hmem_w.2
      exact ⟨transfer t 0, transfer 0 t⟩
    have hstate (u : Nat) : ((encode source).unfold.state u).fields[n + 2]?.getD [] =
        (((source.objects.at u).references).filter (fun r => r.1 == d)).map
          (fun r => [source.objects.identities.ids[r.2.1], source.objects.identities.ids[r.2.2]]) := by
      rw [encode_unfold]
      simpa [d, Nat.add_comm 2] using
        encode_references source.objects.identities (source.objects.at u) (source.valuesAt u) d
    rw [hstate t, hstate 0]
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨⟨d', x, y⟩, ⟨hmem, hdeq⟩, rfl⟩
      subst hdeq
      exact ⟨(d, x, y), ⟨(href_iff x y).mp hmem, rfl⟩, rfl⟩
    · rintro ⟨⟨d', x, y⟩, ⟨hmem, hdeq⟩, rfl⟩
      subst hdeq
      exact ⟨(d, x, y), ⟨(href_iff x y).mpr hmem, rfl⟩, rfl⟩

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Completeness of `staticLivenessFacts` for an encoded source witness. -/
theorem TraceRep.staticLivenessFacts_complete {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (p : Fin k) (w : Nat)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source)
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (f : Formula) (member : f ∈ staticLivenessFacts v table) :
    f.Holds (schema v) w target.unfold [] 0 := by
  unfold staticLivenessFacts at member
  dsimp only at member
  split at member
  · have eq := List.mem_singleton.mp member
    subst f
    apply (always_holds (.equal _ _)).mpr
    intro t _ row
    have hpool_t := staticPool_meaning rep table w [] t
    have hlive_t1 : Relations.Unary rep.label {y : Fin o | (source.objects.at (t + 1)).live[y] = true}
        ((Rel.prime (live v)).eval (schema v) w target.unfold [] t) := by
      rw [prime_eval]
      exact rep.live_meaning w [] (t + 1)
    have hinter_t := Relations.unary_inter rep.label_injective
      (staticPool_term v table) (live_term v) hpool_t (rep.live_meaning w [] t)
    have hinter_t1 := Relations.unary_inter rep.label_injective
      (staticPool_term v table) (.prime (live_term v)) hpool_t hlive_t1
    change row ∈ ((staticPool v table).inter (live v)).eval (schema v) w target.unfold [] t ↔
      row ∈ ((staticPool v table).inter (.prime (live v))).eval (schema v) w target.unfold [] t
    rw [hinter_t, hinter_t1]
    have step (u j : Nat) (x : Fin o)
        (hpool : isStaticConcreteWith v (staticChainTable v table)
          source.objects.identities.directType[x] = true)
        (hlive : (source.objects.at u).live[x] = true) :
        (source.objects.at j).live[x] = true := by
      unfold isStaticConcreteWith at hpool
      simp only [Bool.and_eq_true] at hpool
      obtain ⟨d, hancMem, hsc⟩ := List.any_eq_true.mp hpool.2
      have hanc := SemanticsBridge.BehavioralStructural.ancestor_sound
        v.checked.2.1 v.checked.1.2.2.2.2.1 hancMem
      exact Clafer.Behavioral.CapacityBounds.staticFinalChain_always_live
        (SemanticsBridge.BehavioralStructural.interpret v.core)
        (completeTrace v p source)
        (SemanticsBridge.Behavioral.Modifiers.declared table) valid hmod
        (staticChain_sound v table d hsc) (Sum.inl x) hanc ⟨u, hlive⟩ j
    constructor
    · rintro ⟨x, ⟨hpool, hlive⟩, rfl⟩
      exact ⟨x, ⟨hpool, step t (t + 1) x hpool hlive⟩, rfl⟩
    · rintro ⟨x, ⟨hpool, hlive⟩, rfl⟩
      exact ⟨x, ⟨hpool, step (t + 1) t x hpool hlive⟩, rfl⟩
  · contradiction

end ClaferCompiler.Correctness.Behavioral.Full
