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
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k := Vector.replicate k none) :
    (schemaFor v table caps).declarations = (schema v).declarations := rfl

theorem schemaFor_mutableSignatures (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k := Vector.replicate k none) :
    (schemaFor v table caps).mutableSignatures = (schema v).mutableSignatures := rfl

theorem staticPool_term (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k := Vector.replicate k none) :
    (staticPool v table caps).Term := by
  apply union_term _ _ _ (.empty _)
  intro r hr
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
  exact .sig _

theorem staticIntRefPool_term (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k := Vector.replicate k none) :
    (staticIntRefPool v table caps).Term := by
  apply union_term _ _ _ (.empty _)
  intro r hr
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
  exact .sig _

theorem staticLivenessFacts_built (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (f : Formula) (member : f ∈ staticLivenessFacts v table caps) : f.Built := by
  unfold staticLivenessFacts at member
  dsimp only at member
  split at member
  · have eq := List.mem_singleton.mp member
    subst f
    exact .unary .always (.equal _ _)
  · contradiction

theorem staticLivenessFacts_defined (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (s : Schema) (w : Nat) (τ : Trace) (e : Environment) (t : Nat)
    (f : Formula) (member : f ∈ staticLivenessFacts v table caps) : f.Defined s w τ e t := by
  unfold staticLivenessFacts at member
  dsimp only at member
  split at member
  · have eq := List.mem_singleton.mp member
    subst f
    exact fun _ _ => True.intro
  · contradiction

theorem staticIntRefFacts_built (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (f : Formula) (member : f ∈ staticIntRefFacts v table caps) : f.Built := by
  unfold staticIntRefFacts at member
  dsimp only at member
  split at member
  · have eq := List.mem_singleton.mp member
    subst f
    exact .unary .always (.equal _ _)
  · contradiction

theorem staticIntRefFacts_defined (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (s : Schema) (w : Nat) (τ : Trace) (e : Environment) (t : Nat)
    (f : Formula) (member : f ∈ staticIntRefFacts v table caps) : f.Defined s w τ e t := by
  unfold staticIntRefFacts at member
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
    (hasFinal : Vector Bool k) (minInit : Vector Nat k) (caps : Vector (Option Nat) k)
    (known : Vector Bool k)
    (hknown : ∀ d : Fin k, known[d] = true → integerDeclaration v d = false) :
    ∀ d : Fin k, (staticChainStep v hasFinal minInit caps known)[d] = true →
      integerDeclaration v d = false := by
  intro d h
  simp only [staticChainStep, vector_getElem_ofFn_fin, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  rcases h with prev | ⟨nonint, _⟩
  · exact hknown d prev
  · exact nonint

private theorem staticChainTableLoop_noninteger (v : IR.BehavioralStructural.Validated k)
    (hasFinal : Vector Bool k) (minInit : Vector Nat k) (caps : Vector (Option Nat) k) :
    ∀ n (known : Vector Bool k),
      (∀ d : Fin k, known[d] = true → integerDeclaration v d = false) →
      ∀ d : Fin k, (staticChainTableLoop v hasFinal minInit caps n known)[d] = true →
        integerDeclaration v d = false
  | 0, _, hknown, d, h => hknown d h
  | n + 1, known, hknown, d, h => by
    unfold staticChainTableLoop at h
    dsimp only at h
    split at h
    · exact hknown d h
    · exact staticChainTableLoop_noninteger v hasFinal minInit caps n _
        (staticChainStep_noninteger v hasFinal minInit caps known hknown) d h

theorem staticChain_noninteger (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (h : staticChain v table d caps = true) : integerDeclaration v d = false :=
  staticChainTableLoop_noninteger v _ _ caps k (Vector.replicate k false)
    (fun _ h0 => by simp at h0) d h

/-! ### Modifier-only static chain correspondence with upstream `StaticFinalChain` -/

-- [proof->req~compiler-full-behavioral-correctness~1]
private theorem staticChainStep_none_sound (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (hasFinal : Vector Bool k) (minInit : Vector Nat k) (known : Vector Bool k)
    (hfinal : ∀ d : Fin k, hasFinal[d] = true → hasEffectiveModifier v table d .final = true)
    (hknown : ∀ d : Fin k, known[d] = true →
      Clafer.Behavioral.CapacityBounds.StaticFinalChain
        (SemanticsBridge.BehavioralStructural.interpret v.core)
        (SemanticsBridge.Behavioral.Modifiers.declared table) d) :
    ∀ d : Fin k, (staticChainStep v hasFinal minInit (Vector.replicate k none) known)[d] = true →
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
        have hrep : (Vector.replicate k (none : Option Nat))[d] = none := by simp
        simp only [hpar, hrep, Bool.or_false, Bool.and_eq_true] at hchild
        have hfin : Clafer.Behavioral.Modifiers.Effective
            (SemanticsBridge.BehavioralStructural.interpret v.core).family
            (SemanticsBridge.Behavioral.Modifiers.declared table) d .final :=
          (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .final).mp
            ((hasEffectiveModifier_iff v table d .final).mp (hfinal d hchild.2))
        exact .concrete hfin hpar (hknown q hchild.1)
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

private theorem staticChainTableLoop_none_sound (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (hasFinal : Vector Bool k) (minInit : Vector Nat k)
    (hfinal : ∀ d : Fin k, hasFinal[d] = true → hasEffectiveModifier v table d .final = true) :
    ∀ n (known : Vector Bool k),
      (∀ d : Fin k, known[d] = true →
        Clafer.Behavioral.CapacityBounds.StaticFinalChain
          (SemanticsBridge.BehavioralStructural.interpret v.core)
          (SemanticsBridge.Behavioral.Modifiers.declared table) d) →
      ∀ d : Fin k, (staticChainTableLoop v hasFinal minInit (Vector.replicate k none) n known)[d] = true →
        Clafer.Behavioral.CapacityBounds.StaticFinalChain
          (SemanticsBridge.BehavioralStructural.interpret v.core)
          (SemanticsBridge.Behavioral.Modifiers.declared table) d
  | 0, _, hknown, d, h => hknown d h
  | n + 1, known, hknown, d, h => by
    unfold staticChainTableLoop at h
    dsimp only at h
    split at h
    · exact hknown d h
    · exact staticChainTableLoop_none_sound v table hasFinal minInit hfinal n _
        (staticChainStep_none_sound v table hasFinal minInit known hfinal hknown) d h

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Without declaration scope caps, executable static finality detection implies
the upstream `StaticFinalChain` inductive predicate. -/
theorem staticChain_sound (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (h : staticChain v table d = true) :
    Clafer.Behavioral.CapacityBounds.StaticFinalChain
      (SemanticsBridge.BehavioralStructural.interpret v.core)
      (SemanticsBridge.Behavioral.Modifiers.declared table) d :=
  staticChainTableLoop_none_sound v table
    (Vector.ofFn fun d => hasEffectiveModifier v table d .final)
    _
    (fun d hd => by simpa using hd)
    k (Vector.replicate k false) (fun _ h0 => by simp at h0) d h

/-! ### Initial live lower bounds (`minInitLive`) and pigeonhole saturation -/

/-- At least `n` distinct instances of declaration `d` are live at `t = 0`. -/
def HasInitLive {U : Type} (m : Clafer.Behavioral.Structural.Core k)
    (τ : Clafer.Behavioral.Trace (Fin k) U) (d : Fin k) (n : Nat) : Prop :=
  ∃ P₀ : Finset U, P₀.card = n ∧ ∀ x ∈ P₀, x ∈ (τ.raw m.toEffectiveCore 0).head d

/-- Any ever-live instance of `d` is live at every time step `t : Nat`. -/
def AlwaysLive {U : Type} (m : Clafer.Behavioral.Structural.Core k)
    (τ : Clafer.Behavioral.Trace (Fin k) U) (d : Fin k) : Prop :=
  ∀ x, m.toEffectiveCore.Ancestor (τ.identities.directType x) d →
    (∃ t₀, x ∈ τ.live t₀) → ∀ t, x ∈ τ.live t

private theorem hasInitLive_zero {U : Type} (m : Clafer.Behavioral.Structural.Core k)
    (τ : Clafer.Behavioral.Trace (Fin k) U) (d : Fin k) : HasInitLive m τ d 0 :=
  ⟨∅, rfl, fun _ h => by simp at h⟩

private theorem hasInitLive_mono {U : Type} {m : Clafer.Behavioral.Structural.Core k}
    {τ : Clafer.Behavioral.Trace (Fin k) U} {d : Fin k} {n n' : Nat}
    (h : HasInitLive m τ d n) (hle : n' ≤ n) : HasInitLive m τ d n' := by
  obtain ⟨P₀, hcard, hmem⟩ := h
  obtain ⟨Q₀, hsub, hQcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hle)
  exact ⟨Q₀, hQcard, fun x hx => hmem x (hsub hx)⟩

private theorem ancestor_total (v : IR.BehavioralStructural.Validated k)
    {t a b : Fin k}
    (ha : (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore.Ancestor t a)
    (hb : (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore.Ancestor t b) :
    (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore.Ancestor a b ∨
    (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore.Ancestor b a := by
  induction ha using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hb
  | @head x y hxy hya ih =>
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨y', hxy', hy'b⟩
    · exact Or.inr (Relation.ReflTransGen.head hxy hya)
    · have heq : y = y' := Option.some.inj (hxy.symm.trans hxy')
      subst heq
      exact ih hy'b

private theorem ancestor_rank_lt (v : IR.BehavioralStructural.Validated k)
    {a b : Fin k}
    (hab : (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore.Ancestor a b)
    (hne : a ≠ b) :
    v.certificate.superRank[b] < v.certificate.superRank[a] := by
  induction hab using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd rfl hne
  | @head x y hxy _ ih =>
    have hlt : v.certificate.superRank[y] < v.certificate.superRank[x] :=
      v.checked.1.2.2.2.2.1 x y hxy
    by_cases hy : y = b
    · subst hy; exact hlt
    · exact Nat.lt_trans (ih hy) hlt

private theorem directSubtypes_disjoint {U : Type} (v : IR.BehavioralStructural.Validated k)
    (τ : Clafer.Behavioral.Trace (Fin k) U) {d c₁ c₂ : Fin k}
    (hs₁ : (v.core.structural.get c₁).super = some d)
    (hs₂ : (v.core.structural.get c₂).super = some d)
    (hne : c₁ ≠ c₂) {x : U}
    (hx₁ : x ∈ (τ.raw (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).head c₁)
    (hx₂ : x ∈ (τ.raw (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).head c₂) :
    False := by
  have contra : ∀ {a b : Fin k},
      (v.core.structural.get a).super = some d →
      (v.core.structural.get b).super = some d →
      a ≠ b →
      (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore.Ancestor a b →
      False := by
    intro a b hsa hsb hab hanc
    rcases Relation.ReflTransGen.cases_head hanc with rfl | ⟨y, hay, hyb⟩
    · exact hab rfl
    · have hyd : d = y := Option.some.inj (hsa.symm.trans hay)
      rcases hyd with rfl
      have hrb : v.certificate.superRank[d] < v.certificate.superRank[b] :=
        v.checked.1.2.2.2.2.1 b d hsb
      by_cases hdb : b = d
      · rcases hdb with rfl; omega
      · have hbd := ancestor_rank_lt v hyb (Ne.symm hdb)
        omega
  rcases ancestor_total v hx₁.2 hx₂.2 with h12 | h21
  · exact contra hs₁ hs₂ hne h12
  · exact contra hs₂ hs₁ hne.symm h21

private theorem foldl_add_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private theorem hasInitLive_subtypes {U : Type} (v : IR.BehavioralStructural.Validated k)
    (τ : Clafer.Behavioral.Trace (Fin k) U) (d : Fin k) (known : Vector Nat k)
    (hknown : ∀ c : Fin k, HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ c known[c])
    (cs : List (Fin k)) (hnodup : cs.Nodup)
    (hsub : ∀ c ∈ cs, (v.core.structural.get c).super = some d) :
    ∃ P₀ : Finset U, P₀.card = cs.foldl (fun acc c => acc + known[c]) 0 ∧
      ∀ x ∈ P₀, ∃ c ∈ cs, x ∈ (τ.raw (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).head c := by
  classical
  induction cs with
  | nil =>
    exact ⟨∅, rfl, fun _ h => by simp at h⟩
  | cons c rest ih =>
    obtain ⟨hc_not_mem, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    obtain ⟨Pc, hPc_card, hPc_mem⟩ := hknown c
    obtain ⟨Pr, hPr_card, hPr_mem⟩ := ih hrest_nodup (fun c' hc' => hsub c' (List.mem_cons_of_mem c hc'))
    have hdisj : Disjoint Pc Pr := by
      rw [Finset.disjoint_left]
      intro x hxPc hxPr
      obtain ⟨c', hc'r, hxc'⟩ := hPr_mem x hxPr
      have hne : c ≠ c' := fun heq => hc_not_mem (heq ▸ hc'r)
      exact directSubtypes_disjoint v τ (hsub c List.mem_cons_self)
        (hsub c' (List.mem_cons_of_mem c hc'r)) hne (hPc_mem x hxPc) hxc'
    refine ⟨Pc ∪ Pr, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, hPc_card, hPr_card]
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init (fun a => known[a]) rest known[c]]
    · intro x hx
      rcases Finset.mem_union.mp hx with hxPc | hxPr
      · exact ⟨c, List.mem_cons_self, hPc_mem x hxPc⟩
      · obtain ⟨c', hc'r, hxc'⟩ := hPr_mem x hxPr
        exact ⟨c', List.mem_cons_of_mem c hc'r, hxc'⟩

private theorem hasInitLive_of_initial_parent_set {U : Type}
    (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (τ : Clafer.Behavioral.Trace (Fin k) U)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ)
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    {d q : Fin k} (hpar : (v.core.structural.get d).parent = some q)
    (hinit : hasEffectiveModifier v table d .initial = true)
    (Q₀ : Finset U)
    (hQ : ∀ q₀ ∈ Q₀, q₀ ∈ (τ.raw (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).head q) :
    HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d Q₀.card := by
  classical
  have hinit_eff : Clafer.Behavioral.Modifiers.Effective
      (SemanticsBridge.BehavioralStructural.interpret v.core).family
      (SemanticsBridge.Behavioral.Modifiers.declared table) d .initial :=
    (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .initial).mp
      ((hasEffectiveModifier_iff v table d .initial).mp hinit)
  have hex : ∀ q₀ : Q₀, ∃ x : U,
      (τ.raw (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).contains d q₀.val x := by
    intro q₀
    have hne := (hmod d).1 hinit_eff 0 q₀.val ⟨q, hpar, hQ q₀.val q₀.property⟩
      ((τ.starts_zero q₀.val).mpr (hQ q₀.val q₀.property).1)
    exact hne
  let f : Q₀ → U := fun q₀ => Classical.choose (hex q₀)
  have hf_cont : ∀ q₀ : Q₀,
      (τ.raw (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).contains d q₀.val (f q₀) :=
    fun q₀ => Classical.choose_spec (hex q₀)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have ha := (hf_cont a).1.2.2
    have hb := (hf_cont b).1.2.2
    rw [hab] at ha
    exact Subtype.ext (Option.some.inj (ha.symm.trans hb))
  refine ⟨Q₀.attach.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
  · intro x hx
    obtain ⟨q₀, _, rfl⟩ := Finset.mem_image.mp hx
    exact ((valid.states 0).typed.1 d q₀.val (f q₀) (hf_cont q₀)).1

private theorem minInitLiveStep_sound {U : Type} (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (τ : Clafer.Behavioral.Trace (Fin k) U)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ)
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (childLower : Vector Nat k) (cap : Option Nat) (known : Vector Nat k)
    (hlower : ∀ d : Fin k, childLower[d] = initChildLower v table d)
    (hknown : ∀ d : Fin k, HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d known[d]) :
    ∀ d : Fin k, HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d
      (minInitLiveStep v childLower cap known)[d] := by
  classical
  intro d
  simp only [minInitLiveStep, vector_getElem_ofFn_fin]
  split
  · exact hasInitLive_zero _ _ _
  · suffices hraw : HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d
        (max known[d] (max (if d == v.core.structural.root then 1 else 0)
          (max (match (v.core.structural.get d).parent with
            | some q => known[q] * childLower[d]
            | none => 0)
            (((List.finRange k).filter fun c =>
              !integerDeclaration v c && (v.core.structural.get c).super == some d).foldl
              (fun acc c => acc + known[c]) 0)))) by
      cases cap with
      | none => exact hraw
      | some c => exact hasInitLive_mono hraw (Nat.min_le_right _ _)
    have hmax : ∀ {a b : Nat},
        HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d a →
        HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d b →
        HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d (max a b) := by
      intro a b ha hb
      rcases Nat.le_total a b with hle | hle
      · rw [Nat.max_eq_right hle]; exact hb
      · rw [Nat.max_eq_left hle]; exact ha
    apply hmax (hknown d)
    apply hmax
    · split
      · rename_i hroot
        have eq : d = v.core.structural.root := beq_iff_eq.mp hroot
        subst eq
        refine ⟨{τ.identities.root}, Finset.card_singleton _, ?_⟩
        intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact ((valid.states 0).root_head τ.identities.root).mpr rfl
      · exact hasInitLive_zero _ _ _
    · apply hmax
      · cases hpar : (v.core.structural.get d).parent with
        | none =>
          exact hasInitLive_zero _ _ _
        | some q =>
          rw [hlower d]
          dsimp only [initChildLower]
          obtain ⟨Q₀, hQcard, hQmem⟩ := hknown q
          split
          · rename_i hinit
            by_cases hl : 1 ≤ (v.core.structural.get d).localBounds.lower
            · rw [Nat.max_eq_left hl]
              obtain ⟨P₀, hPcard, hPmem⟩ :=
                Clafer.Behavioral.CapacityBounds.exists_initial_parents_of_parent_set
                  (SemanticsBridge.BehavioralStructural.interpret v.core) τ valid hpar Q₀ hQmem le_rfl
              exact ⟨P₀, hQcard ▸ hPcard, hPmem⟩
            · have hl0 : (v.core.structural.get d).localBounds.lower = 0 := by omega
              rw [hl0, Nat.max_eq_right (Nat.zero_le 1), Nat.mul_one, ← hQcard]
              exact hasInitLive_of_initial_parent_set v table τ valid hmod hpar hinit Q₀ hQmem
          · obtain ⟨P₀, hPcard, hPmem⟩ :=
              Clafer.Behavioral.CapacityBounds.exists_initial_parents_of_parent_set
                (SemanticsBridge.BehavioralStructural.interpret v.core) τ valid hpar Q₀ hQmem le_rfl
            exact ⟨P₀, hQcard ▸ hPcard, hPmem⟩
      · let subs := (List.finRange k).filter fun c =>
          !integerDeclaration v c && (v.core.structural.get c).super == some d
        have hnodup : subs.Nodup := (List.nodup_finRange k).filter _
        have hsub : ∀ c ∈ subs, (v.core.structural.get c).super = some d := by
          intro c hc
          have hf := (List.mem_filter.mp hc).2
          simp only [Bool.and_eq_true, beq_iff_eq] at hf
          exact hf.2
        obtain ⟨P₀, hPcard, hPmem⟩ := hasInitLive_subtypes v τ d known hknown subs hnodup hsub
        refine ⟨P₀, hPcard, fun x hx => ?_⟩
        obtain ⟨c, hc, hxc⟩ := hPmem x hx
        have hsuper : (v.core.structural.get c).super = some d := hsub c hc
        exact ⟨hxc.1, hxc.2.tail hsuper⟩

private theorem minInitLiveLoop_sound {U : Type} (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (τ : Clafer.Behavioral.Trace (Fin k) U)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ)
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (childLower : Vector Nat k) (cap : Option Nat)
    (hlower : ∀ d : Fin k, childLower[d] = initChildLower v table d) :
    ∀ n (known : Vector Nat k),
      (∀ d : Fin k, HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d known[d]) →
      ∀ d : Fin k, HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d
        (minInitLiveLoop v childLower cap n known)[d]
  | 0, _, hknown, d => hknown d
  | n + 1, known, hknown, d => by
    unfold minInitLiveLoop
    dsimp only
    split
    · exact hknown d
    · exact minInitLiveLoop_sound v table τ valid hmod childLower cap hlower n _
        (minInitLiveStep_sound v table τ valid hmod childLower cap known hlower hknown) d

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Every conservative lower bound computed by `minInitLive` is witnessed by
that many distinct live instances at `t = 0`. -/
theorem minInitLive_sound {U : Type} (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (τ : Clafer.Behavioral.Trace (Fin k) U)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ)
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (d : Fin k) :
    HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d
      (minInitLiveTable v table caps)[d] :=
  minInitLiveLoop_sound v table τ valid hmod
    (Vector.ofFn fun d => initChildLower v table d) (minInitLiveCap caps)
    (fun d => by simp) k (Vector.replicate k 0)
    (fun d => by simpa using hasInitLive_zero _ _ d) d

private theorem encard_biUnion_disjoint {U : Type} (R : Finset U) (F : U → Set U)
    (hdisj : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (F a) (F b)) :
    (⋃ q ∈ (R : Set U), F q).encard = ∑ q ∈ R, (F q).encard := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (F x) (F y) :=
      fun x hx y hy hxy => hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    have hdisj_a : Disjoint (F a) (⋃ q ∈ (s : Set U), F q) := by
      rw [Set.disjoint_iUnion₂_right]
      intro q hq
      exact hdisj a (Finset.mem_insert_self a s) q (Finset.mem_insert_of_mem hq)
        (fun heq => ha (heq ▸ hq))
    rw [Finset.coe_insert, Set.biUnion_insert, Set.encard_union_eq hdisj_a,
      ih hdisj_s, Finset.sum_insert ha]

private theorem eq_of_subset_of_encard_ge {U : Type} {A B : Set U}
    (hsub : A ⊆ B) (hfin : B.Finite) (hle : B.encard ≤ A.encard) : A = B := by
  have hAfin : A.Finite := hfin.subset hsub
  have hnc : B.ncard ≤ A.ncard := by
    rw [← Nat.cast_le (α := ENat), hfin.cast_ncard_eq, hAfin.cast_ncard_eq]
    exact hle
  exact Set.eq_of_subset_of_ncard_le hsub hnc hfin

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Pigeonhole saturation for mandatory children: when a permanently live parent
declaration `q` has at least `M` distinct live instances at `t = 0`, child `d`
has lower multiplicity at least `l`, and trace-wide scope `S ≤ M * l`,
every ever-live instance of `d` is live at every time step `t : Nat`. -/
theorem pigeonhole_saturated_always_live {U : Type}
    (m : Clafer.Behavioral.Structural.Core k)
    (τ : Clafer.Behavioral.Trace (Fin k) U)
    (scopes : Fin k → Option Nat)
    (hv : Clafer.Behavioral.Structural.Valid m τ)
    (hs : Clafer.Behavioral.TraceSystem.WithinScope m.toEffectiveCore τ scopes)
    {d q : Fin k} (hpar : m.family.parent d = some q)
    (hq_live : AlwaysLive m τ q)
    {M l S : Nat}
    (hQ_init : HasInitLive m τ q M)
    (hlow : l ≤ (m.family.multiplicity d).lower)
    (hscope : scopes d = some S) (hS : S ≤ M * l) :
    AlwaysLive m τ d := by
  classical
  obtain ⟨Q₀, hQcard, hQmem⟩ := hQ_init
  have hq_all : ∀ q₀ ∈ Q₀, ∀ t : Nat, q₀ ∈ (τ.raw m.toEffectiveCore t).head q := fun q₀ hq₀ t =>
    ⟨hq_live q₀ (hQmem q₀ hq₀).2 ⟨0, (hQmem q₀ hq₀).1⟩ t, (hQmem q₀ hq₀).2⟩
  have hheads_ge : ∀ q₀ ∈ Q₀, ∀ t : Nat,
      (l : ENat) ≤ (Clafer.Behavioral.ReferenceObservation.heads
        (Clafer.Behavioral.Structural.current m τ t) d q₀).encard := fun q₀ hq₀ t =>
    le_trans (Nat.cast_le.mpr hlow)
      (Clafer.Behavioral.CapacityBounds.heads_encard_ge_lower m τ hv hpar (hq_all q₀ hq₀ t))
  have hever_ge : ∀ q₀ ∈ Q₀,
      (l : ENat) ≤ (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).encard :=
    fun q₀ hq₀ => le_trans (hheads_ge q₀ hq₀ 0)
      (Set.encard_le_encard (Clafer.Behavioral.CapacityBounds.heads_subset_everLiveUnder m τ 0 d q₀))
  let U₀ : Set U := ⋃ q₀ ∈ (Q₀ : Set U),
    Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀
  have hdisj : ∀ a ∈ Q₀, ∀ b ∈ Q₀, a ≠ b →
      Disjoint (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d a)
        (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d b) :=
    fun _ _ _ _ hab => Clafer.Behavioral.CapacityBounds.everLiveUnder_disjoint m.toEffectiveCore τ d hab
  have hU₀_card : U₀.encard = ∑ q₀ ∈ Q₀,
      (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).encard :=
    encard_biUnion_disjoint Q₀ _ hdisj
  have hU₀_sub : U₀ ⊆ Clafer.Behavioral.TraceSystem.EverLive m.toEffectiveCore τ d :=
    Set.iUnion₂_subset (fun q₀ _ => Clafer.Behavioral.CapacityBounds.everLiveUnder_subset_everLive _ _ _ _)
  have hsum_const : ∑ _q₀ ∈ Q₀, (l : ENat) = ((M * l : Nat) : ENat) := by
    rw [Finset.sum_const, nsmul_eq_mul, hQcard, Nat.cast_mul]
  have hsum_ge : ((M * l : Nat) : ENat) ≤ ∑ q₀ ∈ Q₀,
      (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).encard := by
    rw [← hsum_const]
    exact Finset.sum_le_sum hever_ge
  have hEver_le_S : (Clafer.Behavioral.TraceSystem.EverLive m.toEffectiveCore τ d).encard ≤ (S : ENat) :=
    hs d S hscope
  have hEver_le_Ml : (Clafer.Behavioral.TraceSystem.EverLive m.toEffectiveCore τ d).encard ≤ ((M * l : Nat) : ENat) :=
    le_trans hEver_le_S (Nat.cast_le.mpr hS)
  have hEver_fin : (Clafer.Behavioral.TraceSystem.EverLive m.toEffectiveCore τ d).Finite :=
    Set.encard_ne_top_iff.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hEver_le_Ml)
  have hEver_le_U₀ : (Clafer.Behavioral.TraceSystem.EverLive m.toEffectiveCore τ d).encard ≤ U₀.encard :=
    le_trans hEver_le_Ml (hU₀_card ▸ hsum_ge)
  have hU₀_eq_Ever : U₀ = Clafer.Behavioral.TraceSystem.EverLive m.toEffectiveCore τ d :=
    eq_of_subset_of_encard_ge hU₀_sub hEver_fin hEver_le_U₀
  have hsum_le : ∑ q₀ ∈ Q₀,
      (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).encard ≤
      ((M * l : Nat) : ENat) := by
    rw [← hU₀_card]
    exact le_trans (Set.encard_le_encard hU₀_sub) hEver_le_Ml
  have hever_eq_l : ∀ q₀ ∈ Q₀,
      (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).encard = (l : ENat) := by
    intro q₀ hq₀
    apply le_antisymm _ (hever_ge q₀ hq₀)
    have hsplit : ∑ q₁ ∈ Q₀,
        (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₁).encard =
        (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).encard +
        ∑ q₁ ∈ Q₀.erase q₀,
          (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₁).encard :=
      (Finset.add_sum_erase Q₀ _ hq₀).symm
    have herase_ge : (((Q₀.erase q₀).card * l : Nat) : ENat) ≤
        ∑ q₁ ∈ Q₀.erase q₀,
          (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₁).encard := by
      calc (((Q₀.erase q₀).card * l : Nat) : ENat)
          = ∑ _q₁ ∈ Q₀.erase q₀, (l : ENat) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
        _ ≤ _ := Finset.sum_le_sum (fun q₁ hq₁ => hever_ge q₁ (Finset.mem_of_mem_erase hq₁))
    have hbound : (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).encard +
        (((Q₀.erase q₀).card * l : Nat) : ENat) ≤ ((M * l : Nat) : ENat) :=
      le_trans (add_le_add le_rfl herase_ge) (hsplit ▸ hsum_le)
    have hcard_erase : (Q₀.erase q₀).card + 1 = M := by
      rw [Finset.card_erase_add_one hq₀, hQcard]
    cases hval : (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).encard with
    | top =>
      rw [hval] at hbound
      have htop : ((M * l : Nat) : ENat) = ⊤ := by simpa using hbound
      exact absurd htop (ENat.natCast_ne_top _)
    | coe a =>
      rw [hval] at hbound
      have hnat : a + (Q₀.erase q₀).card * l ≤ M * l := by
        have : ((a + (Q₀.erase q₀).card * l : Nat) : ENat) ≤ ((M * l : Nat) : ENat) := by
          simpa [Nat.cast_add] using hbound
        exact Nat.cast_le.mp this
      have hMl : M * l = l + (Q₀.erase q₀).card * l := by
        rw [← hcard_erase, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.cast_le.mpr (by omega)
  intro x hanc hlive t
  have hxEver : x ∈ Clafer.Behavioral.TraceSystem.EverLive m.toEffectiveCore τ d := ⟨hlive, hanc⟩
  rw [← hU₀_eq_Ever] at hxEver
  obtain ⟨q₀, hq₀, hxq₀⟩ := Set.mem_iUnion₂.mp hxEver
  have hfin_q₀ : (Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀).Finite :=
    Set.encard_ne_top_iff.mp (by rw [hever_eq_l q₀ hq₀]; exact ENat.natCast_ne_top _)
  have hheads_eq : Clafer.Behavioral.ReferenceObservation.heads
      (Clafer.Behavioral.Structural.current m τ t) d q₀ =
      Clafer.Behavioral.CapacityBounds.EverLiveUnder m.toEffectiveCore τ d q₀ :=
    eq_of_subset_of_encard_ge
      (Clafer.Behavioral.CapacityBounds.heads_subset_everLiveUnder m τ t d q₀)
      hfin_q₀ ((hever_eq_l q₀ hq₀).symm ▸ hheads_ge q₀ hq₀ t)
  rw [← hheads_eq] at hxq₀
  exact hxq₀.1.2.1

private theorem staticChainStep_always_live {U : Type}
    (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (τ : Clafer.Behavioral.Trace (Fin k) U)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ)
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (hscope : Clafer.Behavioral.TraceSystem.WithinScope
      (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore τ (fun d => caps[d]))
    (hasFinal : Vector Bool k) (minInit : Vector Nat k) (known : Vector Bool k)
    (hfinal : ∀ d : Fin k, hasFinal[d] = true → hasEffectiveModifier v table d .final = true)
    (hminInit : ∀ d : Fin k, HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d minInit[d])
    (hknown : ∀ d : Fin k, known[d] = true →
      AlwaysLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d) :
    ∀ d : Fin k, (staticChainStep v hasFinal minInit caps known)[d] = true →
      AlwaysLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d := by
  intro d h
  simp only [staticChainStep, vector_getElem_ofFn_fin, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with prev | ⟨_, cases⟩
  · exact hknown d prev
  · rcases cases with (hroot | hchild) | ⟨_, habs⟩
    · have eq : d = v.core.structural.root := beq_iff_eq.mp hroot
      subst eq
      rintro x hanc ⟨t₀, hxt₀⟩ t
      have hr : x = τ.identities.root := ((valid.states t₀).root_head x).mp ⟨hxt₀, hanc⟩
      subst hr
      exact valid.root_live t
    · cases hpar : (v.core.structural.get d).parent with
      | none => simp [hpar] at hchild
      | some q =>
        simp only [hpar, Bool.and_eq_true, Bool.or_eq_true] at hchild
        have hq_live := hknown q hchild.1
        rcases hchild.2 with hfin_b | hsat
        · have hfin : Clafer.Behavioral.Modifiers.Effective
              (SemanticsBridge.BehavioralStructural.interpret v.core).family
              (SemanticsBridge.Behavioral.Modifiers.declared table) d .final :=
            (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .final).mp
              ((hasEffectiveModifier_iff v table d .final).mp (hfinal d hfin_b))
          rintro x hanc ⟨t₀, hxt₀⟩ t
          by_cases hxr : x = τ.identities.root
          · subst hxr; exact valid.root_live t
          · have hpar_ne : (SemanticsBridge.BehavioralStructural.interpret v.core).family.parent d ≠ none := by
              change (v.core.structural.get d).parent ≠ none
              rw [hpar]; exact Option.some_ne_none _
            obtain ⟨p₀, hp₀⟩ := valid.identities.parent_exists x hxr
            have hp_t₀ : p₀ ∈ τ.live t₀ := valid.parent_live t₀ x p₀ hxt₀ hp₀
            have hmem_t₀ : x ∈ Clafer.Behavioral.ReferenceObservation.heads
                (Clafer.Behavioral.Structural.current
                  (SemanticsBridge.BehavioralStructural.interpret v.core) τ t₀) d p₀ :=
              ⟨⟨hp_t₀, hxt₀, hp₀⟩, hanc, hpar_ne⟩
            obtain ⟨_, q', hpar', hpc'⟩ := (valid.states t₀).typed.1 d p₀ x hmem_t₀
            have hqq' : q' = q := Option.some.inj (hpar'.symm.trans hpar)
            subst hqq'
            have hp_live : ∀ j, p₀ ∈ τ.live j := hq_live p₀ hpc'.2 ⟨t₀, hp_t₀⟩
            have hstab := ((hmod d).2.1 hfin).1 p₀
            have h0_eq : ∀ j,
                Clafer.Behavioral.ReferenceObservation.heads
                  (Clafer.Behavioral.Structural.current
                    (SemanticsBridge.BehavioralStructural.interpret v.core) τ 0) d p₀ =
                Clafer.Behavioral.ReferenceObservation.heads
                  (Clafer.Behavioral.Structural.current
                    (SemanticsBridge.BehavioralStructural.interpret v.core) τ j) d p₀ :=
              fun j => hstab 0 j (Nat.zero_le j) (fun j' _ _ => hp_live j')
            have hmem_t : x ∈ Clafer.Behavioral.ReferenceObservation.heads
                (Clafer.Behavioral.Structural.current
                  (SemanticsBridge.BehavioralStructural.interpret v.core) τ t) d p₀ := by
              rw [← h0_eq t, h0_eq t₀]
              exact hmem_t₀
            exact hmem_t.1.2.1
        · cases hcap : caps[d] with
          | none => simp [hcap] at hsat
          | some s =>
            simp only [hcap, Bool.and_eq_true, decide_eq_true_eq] at hsat
            exact pigeonhole_saturated_always_live
              (SemanticsBridge.BehavioralStructural.interpret v.core) τ (fun i => caps[i])
              valid hscope hpar hq_live (hminInit q) le_rfl hcap hsat.2
    · rintro x hanc ⟨t₀, hxt₀⟩ t
      let a := τ.identities.directType x
      have row := List.all_eq_true.mp habs a (List.mem_finRange a)
      have hmem : d ∈ v.analysis.ancestors[a] :=
        SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hanc
      have hcont : v.analysis.ancestors[a].contains d = true := List.contains_iff_mem.mpr hmem
      simp only [hcont, Bool.not_true, Bool.false_or] at row
      have hconc : v.core.authoredAbstract[a] = false := valid.identities.concrete x
      simp only [hconc, Bool.false_or] at row
      exact hknown a row x Relation.ReflTransGen.refl ⟨t₀, hxt₀⟩ t

private theorem staticChainTableLoop_always_live {U : Type}
    (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (τ : Clafer.Behavioral.Trace (Fin k) U)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ)
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (hscope : Clafer.Behavioral.TraceSystem.WithinScope
      (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore τ (fun d => caps[d]))
    (hasFinal : Vector Bool k) (minInit : Vector Nat k)
    (hfinal : ∀ d : Fin k, hasFinal[d] = true → hasEffectiveModifier v table d .final = true)
    (hminInit : ∀ d : Fin k, HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d minInit[d]) :
    ∀ n (known : Vector Bool k),
      (∀ d : Fin k, known[d] = true →
        AlwaysLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d) →
      ∀ d : Fin k, (staticChainTableLoop v hasFinal minInit caps n known)[d] = true →
        AlwaysLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d
  | 0, _, hknown, d, h => hknown d h
  | n + 1, known, hknown, d, h => by
    unfold staticChainTableLoop at h
    dsimp only at h
    split at h
    · exact hknown d h
    · exact staticChainTableLoop_always_live v table caps τ valid hmod hscope hasFinal minInit
        hfinal hminInit n _
        (staticChainStep_always_live v table caps τ valid hmod hscope hasFinal minInit known
          hfinal hminInit hknown) d h

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Any instance of a declaration marked by `staticChain` (whether through
`final` chains or pigeonhole-saturated mandatory children under `WithinScope`)
that is ever live is live at every time step `t : Nat`. -/
theorem staticChain_always_live {U : Type}
    (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (τ : Clafer.Behavioral.Trace (Fin k) U)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ)
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) τ
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (hscope : Clafer.Behavioral.TraceSystem.WithinScope
      (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore τ (fun d => caps[d]))
    (d : Fin k) (hd : staticChain v table d caps = true) :
    AlwaysLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ d := by
  have hminInit : ∀ i : Fin k,
      HasInitLive (SemanticsBridge.BehavioralStructural.interpret v.core) τ i
        (if (minInitLiveCap caps).isSome then minInitLiveTable v table caps else Vector.replicate k 0)[i] := by
    intro i
    split
    · exact minInitLive_sound v table caps τ valid hmod i
    · simpa using hasInitLive_zero (SemanticsBridge.BehavioralStructural.interpret v.core) τ i
  exact staticChainTableLoop_always_live v table caps τ valid hmod hscope
    (Vector.ofFn fun d => hasEffectiveModifier v table d .final)
    _
    (fun d hd => by simpa using hd)
    hminInit
    k (Vector.replicate k false) (fun _ h0 => by simp at h0) d hd

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- `SourceBoundsFits` implies upstream `WithinScope` for `scopeCaps v b` on
the completed source trace. -/
theorem sourceBoundsFits_withinScope (v : IR.BehavioralStructural.Validated k)
    (p : Fin k) (primitive : (v.core.structural.get p).origin = .integer)
    (source : ObservedLasso k o steps) (b : Bounds)
    (fits : SourceBoundsFits v source b) :
    Clafer.Behavioral.TraceSystem.WithinScope
      (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore
      (completeTrace v p source) (fun d => (scopeCaps v b)[d]) := by
  intro d S hS
  simp only [scopeCaps, vector_getElem_ofFn_fin] at hS
  cases hint : integerDeclaration v d with
  | true => simp [hint] at hS
  | false =>
    simp only [hint, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hS
    subst S
    let A : Set (Fin o) := {x : Fin o | d ∈ v.analysis.ancestors[source.objects.identities.directType[x]]}
    have hsub : Clafer.Behavioral.TraceSystem.EverLive
        (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore
        (completeTrace v p source) d ⊆ Sum.inl '' A := by
      intro y hy
      cases y with
      | inr z =>
        have hpd : p = d := (primitive_ancestor v p d primitive).mp hy.2
        have htrue := (integerDeclaration_eq v p primitive d).mpr hpd.symm
        rw [hint] at htrue
        contradiction
      | inl x =>
        exact ⟨x, SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hy.2, rfl⟩
    have hle_A : (Clafer.Behavioral.TraceSystem.EverLive
        (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore
        (completeTrace v p source) d).encard ≤ (A.ncard : ENat) := by
      calc (Clafer.Behavioral.TraceSystem.EverLive _ _ d).encard
          ≤ (Sum.inl '' A).encard := Set.encard_le_encard hsub
        _ = A.encard := Function.Injective.encard_image Sum.inl_injective A
        _ = (A.ncard : ENat) := (Set.toFinite A).cast_ncard_eq.symm
    have hle_obj : A.ncard ≤ b.objects := by
      have h1 : A.ncard ≤ (Set.univ : Set (Fin o)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite _)
      have h2 : (Set.univ : Set (Fin o)).ncard = o := by simp
      exact (h2 ▸ h1).trans fits.objects
    have hle_decl : A.ncard ≤ (declaredScope v b d).size := fits.upper d hint
    exact le_trans hle_A (Nat.cast_le.mpr (Nat.le_min.mpr ⟨hle_obj, hle_decl⟩))

theorem compiledModifierExpansions_subset (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (m : Surface.Modifiers.Modifier)
    (item : Surface.Modifiers.Placement k × Expression.Formula k 0)
    (h : item ∈ compiledModifierExpansions v table d caps m) :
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
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (item : Surface.Modifiers.Placement k × Expression.Formula k 0)
    (h : item ∈ compiledObligations v table caps) :
    item ∈ IR.Behavioral.ModifierLowering.obligations v table := by
  obtain ⟨d, hd, h1⟩ := List.mem_flatMap.mp h
  obtain ⟨m, hm, h2⟩ := List.mem_flatMap.mp h1
  exact List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr
    ⟨m, hm, compiledModifierExpansions_subset v table d caps m item h2⟩⟩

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
    (caps : Vector (Option Nat) k)
    (w : Nat) (e : Environment) (t : Nat) :
    Relations.Unary rep.label
      {x : Fin o | isStaticConcreteWith v (staticChainTable v table caps)
        source.objects.identities.directType[x] = true}
      ((staticPool v table caps).eval (schema v) w target.unfold e t) := by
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

private theorem staticIntRefPool_meaning {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (w : Nat) (e : Environment) (t : Nat) :
    Relations.Unary rep.label
      {x : Fin o | isStaticIntRefConcreteWith v table (staticChainTable v table caps)
        source.objects.identities.directType[x] = true}
      ((staticIntRefPool v table caps).eval (schema v) w target.unfold e t) := by
  intro row
  unfold staticIntRefPool staticIntRefPoolWith union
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

private theorem staticIntRef_step_iff {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (w : Nat) (positive : 0 < w) (small : w ≤ 16)
    (fits : ∀ u (x : Fin o), Backend.Alloy.fitsInt w (source.valuesAt u)[x] = true)
    (t : Nat) :
    let sh := Rel.inter (staticIntRefPool v table caps) (live v)
    (Formula.equal (.inter (.values 0) (.product sh .ints))
      (.inter (.prime (.values 0)) (.product sh .ints))).Holds (schema v) w target.unfold [] t ↔
    ∀ x : Fin o,
      isStaticIntRefConcreteWith v table (staticChainTable v table caps)
        source.objects.identities.directType[x] = true →
      (source.objects.at t).live[x] = true →
      (source.valuesAt t)[x] = (source.valuesAt (t + 1))[x] := by
  dsimp only
  let sh := Rel.inter (staticIntRefPool v table caps) (live v)
  have hsh_term : sh.Term := .inter (staticIntRefPool_term v table caps) (live_term v)
  have hsh_u : Relations.Unary rep.label
      {x : Fin o | isStaticIntRefConcreteWith v table (staticChainTable v table caps)
        source.objects.identities.directType[x] = true ∧
        (source.objects.at t).live[x] = true}
      (sh.eval (schema v) w target.unfold [] t) :=
    Relations.unary_inter rep.label_injective (staticIntRefPool_term v table caps) (live_term v)
      (staticIntRefPool_meaning rep table caps w [] t) (rep.live_meaning w [] t)
  have hprod := Mixed.binary_product hsh_term .ints (Mixed.of_objects_unary hsh_u)
    (rep.ints_completed w positive small [] t)
  have hval_t1 : Mixed.Binary rep.atoms
      (fun x y => ∃ a : Fin o, x = Sum.inl a ∧ y = Sum.inr (source.valuesAt (t + 1))[a])
      ((Rel.prime (.values 0)).eval (schema v) w target.unfold [] t) := by
    rw [prime_eval]
    exact rep.values_completed w [] (t + 1)
  have hlhs := Mixed.binary_inter rep.atoms.injective (.values 0) (.product hsh_term .ints)
    (rep.values_completed w [] t) hprod
  have hrhs := Mixed.binary_inter rep.atoms.injective (.prime (.values 0)) (.product hsh_term .ints)
    hval_t1 hprod
  constructor
  · intro heq x hconc hlive
    have hrow := (heq [rep.atoms (Sum.inl x), rep.atoms (Sum.inr (source.valuesAt t)[x])]).mp
      ((hlhs _).mpr ⟨Sum.inl x, Sum.inr (source.valuesAt t)[x],
        ⟨⟨x, rfl, rfl⟩, ⟨⟨x, ⟨hconc, hlive⟩, rfl⟩, ⟨(source.valuesAt t)[x], rfl, fits t x⟩⟩⟩, rfl⟩)
    obtain ⟨a, b, ⟨⟨x', hx', hval'⟩, _⟩, hrowEq⟩ := (hrhs _).mp hrow
    have ha : Sum.inl x = a := rep.atoms.injective (List.cons.inj hrowEq).1
    have hb : Sum.inr (source.valuesAt t)[x] = b :=
      rep.atoms.injective (List.cons.inj (List.cons.inj hrowEq).2).1
    have hxx' : x = x' := Sum.inl.inj (ha.trans hx')
    subst hxx'
    exact Sum.inr.inj (hb.trans hval')
  · intro hstable row
    rw [hlhs row, hrhs row]
    constructor
    · rintro ⟨a, b, ⟨⟨x, rfl, rfl⟩, ⟨⟨x', ⟨hconc, hlive⟩, hx'⟩, _⟩⟩, rfl⟩
      have hxx' : x = x' := Sum.inl.inj hx'.symm
      subst hxx'
      have hv_eq := hstable x hconc hlive
      exact ⟨Sum.inl x, Sum.inr (source.valuesAt (t + 1))[x],
        ⟨⟨x, rfl, rfl⟩, ⟨⟨x, ⟨hconc, hlive⟩, rfl⟩, ⟨_, rfl, fits (t + 1) x⟩⟩⟩,
        by rw [hv_eq]⟩
    · rintro ⟨a, b, ⟨⟨x, rfl, rfl⟩, ⟨⟨x', ⟨hconc, hlive⟩, hx'⟩, _⟩⟩, rfl⟩
      have hxx' : x = x' := Sum.inl.inj hx'.symm
      subst hxx'
      have hv_eq := hstable x hconc hlive
      exact ⟨Sum.inl x, Sum.inr (source.valuesAt t)[x],
        ⟨⟨x, rfl, rfl⟩, ⟨⟨x, ⟨hconc, hlive⟩, rfl⟩, ⟨_, rfl, fits t x⟩⟩⟩,
        by rw [hv_eq]⟩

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
    (caps : Vector (Option Nat) k)
    (p : Fin k) (w : Nat)
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (decl : target.unfold.Declarations (schemaFor v table caps))
    (liveness : ∀ f ∈ staticLivenessFacts v table caps, f.Holds (schema v) w target.unfold [] 0)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (d : Fin k) (hd : staticChain v table d caps = true)
    (t : Nat) (x : Completion o)
    (hanc : (Sets.model v).Ancestor ((completeTrace v p source).identities.directType x) d) :
    x ∈ (completeTrace v p source).live t ↔ x ∈ (completeTrace v p source).live (t + 1) := by
  cases x with
  | inr z => exact Iff.rfl
  | inl x =>
    cases hAll : allStatic v table caps with
    | true =>
      have hmut : (schemaFor v table caps).mutableFields[1]? = some false := by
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
        have hinPool : isStaticConcreteWith v (staticChainTable v table caps) c = true := by
          unfold isStaticConcreteWith
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
          refine ⟨⟨⟨hroot, hconc⟩, hord⟩, List.any_eq_true.mpr ⟨d, hancMem, hd⟩⟩
        have hnonroot : hasNonRootStaticWith v (staticChainTable v table caps) = true := by
          unfold hasNonRootStaticWith
          exact List.any_eq_true.mpr ⟨c, List.mem_finRange c, hinPool⟩
        have hAll' : allStaticWith v (staticChainTable v table caps) = false := hAll
        have hmem : Formula.unary .always
            (.equal (.inter (staticPool v table caps) (live v))
              (.inter (staticPool v table caps) (.prime (live v)))) ∈ staticLivenessFacts v table caps := by
          simp [staticLivenessFacts, staticPool, hAll', hnonroot]
        have halw := liveness _ hmem
        have heq_t : (Formula.equal (.inter (staticPool v table caps) (live v))
            (.inter (staticPool v table caps) (.prime (live v)))).Holds
            (schema v) w target.unfold [] t :=
          (always_holds (.equal _ _)).mp halw t (Nat.zero_le t)
        have hrow := heq_t [.object (rep.label x)]
        have hpool_t := staticPool_meaning rep table caps w [] t
        have hlive_t1 : Relations.Unary rep.label {y : Fin o | (source.objects.at (t + 1)).live[y] = true}
            ((Rel.prime (live v)).eval (schema v) w target.unfold [] t) := by
          rw [prime_eval]
          exact rep.live_meaning w [] (t + 1)
        have hinter_t := Relations.unary_inter rep.label_injective
          (staticPool_term v table caps) (live_term v) hpool_t (rep.live_meaning w [] t)
        have hinter_t1 := Relations.unary_inter rep.label_injective
          (staticPool_term v table caps) (.prime (live_term v)) hpool_t hlive_t1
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
    (caps : Vector (Option Nat) k)
    (p : Fin k) (w : Nat)
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (decl : target.unfold.Declarations (schemaFor v table caps))
    (liveness : ∀ f ∈ staticLivenessFacts v table caps, f.Holds (schema v) w target.unfold [] 0)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (d : Fin k) (hd : staticFinalHeads v table d caps = true) :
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
    exact ⟨⟨hpt1, (rep.static_live_invariant table caps p w ordinary decl liveness valid d hd t x hanc).mp hxt, hpar⟩,
      hanc, hne⟩
  · rintro ⟨⟨_, hxt1, hpar⟩, hanc, hne⟩
    exact ⟨⟨hpt, (rep.static_live_invariant table caps p w ordinary decl liveness valid d hd t x hanc).mpr hxt1, hpar⟩,
      hanc, hne⟩

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem TraceRep.staticFinalRef_sound {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (p : Fin k) (primitive : (v.core.structural.get p).origin = .integer)
    (w : Nat) (positive : 0 < w) (small : w ≤ 16) (shape : PrimitiveShape v)
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (decl : target.unfold.Declarations (schemaFor v table caps))
    (intRefFacts : ∀ f ∈ staticIntRefFacts v table caps, f.Holds (schema v) w target.unfold [] 0)
    (scalarFits : ∀ u (x : Fin o), Backend.Alloy.fitsInt w (source.valuesAt u)[x] = true)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (d : Fin k) (hd : staticFinalRef v table d caps = true) :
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
    have hor : staticRefField v table owner caps = true ∨
        staticIntRefDecl v table d caps = true := by
      have h' : (staticRefFieldWith v table (staticChainTable v table caps) owner ||
          staticIntRefDeclWith v table (staticChainTable v table caps) d) = true := by
        simpa [staticFinalRef, staticFinalRefWith, hown] using hd
      exact Bool.or_eq_true _ _ |>.mp h'
    have howner := SemanticsBridge.BehavioralStructural.owner_sound
      v.checked.2.1 v.checked.1.2.2.2.2.1 hown
    simp only [Set.mem_ofPred_eq, Clafer.Behavioral.Structural.current,
      Clafer.Behavioral.Structural.observed, Clafer.Behavioral.Trace.raw]
    rw [Clafer.Behavioral.InheritedReference.deref_owner howner,
      Clafer.Behavioral.InheritedReference.deref_owner howner]
    simp only [Set.mem_ofPred_eq, hxt, hxt1, hanc, and_self, true_and]
    rcases hor with hsf | hintDecl
    · have hnonint_target : (v.core.structural.get owner).reference.target ≠ some p := by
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
      have hmut : (schemaFor v table caps).mutableFields[2 + owner.val]? = some false := by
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
    · have hint_target : (v.core.structural.get owner).reference.target = some p := by
        unfold staticIntRefDecl staticIntRefDeclWith at hintDecl
        simp only [hown, Bool.and_eq_true] at hintDecl
        cases ht : (v.core.structural.get owner).reference.target with
        | none => simp [ht] at hintDecl
        | some c =>
          simp only [ht] at hintDecl
          have hcp : c = p := (integerDeclaration_eq v p primitive c).mp hintDecl.2
          rcases hcp with rfl
          rfl
      have hint_target_fam :
          ((SemanticsBridge.BehavioralStructural.interpret v.core).family.reference owner).target = some p := by
        cases hr : (v.core.structural.get owner).reference <;>
          simp [SemanticsBridge.BehavioralStructural.interpret, SemanticsBridge.Structural.interpret,
            SemanticsBridge.Structural.reference, Clafer.MCS.ReferenceTo.target,
            IR.Structural.Reference.target, hr] at hint_target ⊢
        all_goals exact hint_target
      cases x with
      | inr z =>
        exact ⟨fun h => (completeDeref_integer_source v p source t owner z y h).elim,
          fun h => (completeDeref_integer_source v p source (t + 1) owner z y h).elim⟩
      | inl x =>
        cases y with
        | inl y₀ =>
          have noObj : ∀ u, (owner, x, y₀) ∉ (source.objects.at u).references := by
            intro u hmem
            obtain ⟨_, target, htarget, hy_head⟩ :=
              (valid.states u).typed.2 owner (Sum.inl x) (Sum.inl y₀) hmem
            have htp : p = target := Option.some.inj (hint_target_fam.symm.trans htarget)
            rcases htp with rfl
            have heq : source.objects.identities.directType[y₀] = p :=
              (ancestor_primitive v p _ primitive shape).mp hy_head.2
            have hi := (integerDeclaration_eq v p primitive _).mpr heq
            rw [ordinary y₀] at hi
            contradiction
          exact ⟨fun h => (noObj t h).elim, fun h => (noObj (t + 1) h).elim⟩
        | inr z =>
          let c := source.objects.identities.directType[x]
          have hancMem : d ∈ v.analysis.ancestors[c] :=
            SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hanc
          have hconc : v.core.authoredAbstract[c] = false := valid.identities.concrete (Sum.inl x)
          have hord : integerDeclaration v c = false := ordinary x
          have hinPool : isStaticIntRefConcreteWith v table (staticChainTable v table caps) c = true := by
            unfold isStaticIntRefConcreteWith
            simp only [Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨⟨hconc, hord⟩, List.any_eq_true.mpr ⟨d, hancMem, hintDecl⟩⟩
          have hhas : hasStaticIntRefWith v table (staticChainTable v table caps) = true := by
            unfold hasStaticIntRefWith
            exact List.any_eq_true.mpr ⟨c, List.mem_finRange c, hinPool⟩
          let sh := Rel.inter (staticIntRefPool v table caps) (live v)
          have hmem : Formula.unary .always
              (.equal (.inter (.values 0) (.product sh .ints))
                (.inter (.prime (.values 0)) (.product sh .ints))) ∈
              staticIntRefFacts v table caps := by
            simp [staticIntRefFacts, staticIntRefPool, sh, hhas]
          have halw := intRefFacts _ hmem
          have heq_t := (always_holds (.equal _ _)).mp halw t (Nat.zero_le t)
          have hval_eq : (source.valuesAt t)[x] = (source.valuesAt (t + 1))[x] :=
            (staticIntRef_step_iff rep table caps w positive small scalarFits t).mp heq_t x hinPool hxt
          change ((v.core.structural.get owner).reference.target = some p ∧
              (source.objects.at t).live[x] = true ∧
              (Sets.model v).Ancestor c owner ∧ (source.valuesAt t)[x] = z) ↔
            ((v.core.structural.get owner).reference.target = some p ∧
              (source.objects.at (t + 1)).live[x] = true ∧
              (Sets.model v).Ancestor c owner ∧ (source.valuesAt (t + 1))[x] = z)
          have hxt' : (source.objects.at t).live[x] = true := hxt
          have hxt1' : (source.objects.at (t + 1)).live[x] = true := hxt1
          simp only [hint_target, hxt', hxt1', hval_eq, true_and]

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
    (caps : Vector (Option Nat) k)
    (primitiveMetadata : ∀ d, integerDeclaration v d = true →
      IR.Behavioral.Modifiers.effective v table d = [])
    (results : List Formula)
    (success : (compiledObligations v table caps).mapM
        (fun item => attached v b fuel (placement v item.1) item.2) = .ok results) :
    (∀ f ∈ results, f.Holds (schema v) b.bitwidth target.unfold [] 0) ↔
      ∀ item ∈ compiledObligations v table caps, SourceModifierItem v p source item := by
  have paired := Expressions.mapM_ok _ _ _ success
  apply paired_forall_mem paired
  intro item itemMember result success
  obtain ⟨d, _, declaration⟩ := List.mem_flatMap.mp itemMember
  obtain ⟨modifier, hm, member⟩ := List.mem_flatMap.mp declaration
  have fullMember := compiledModifierExpansions_subset v table d caps modifier item member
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
liveness and integer-reference invariants, and remaining compiled modifier
obligations together imply the full upstream `Clafer.Behavioral.Modifiers.Holds`
contract. -/
theorem TraceRep.compiled_modifiers_sound {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (b : Bounds) (fuel : Nat)
    (p : Fin k) (primitive : (v.core.structural.get p).origin = .integer)
    (positive : 0 < b.bitwidth) (small : b.bitwidth ≤ 16)
    (capacity : o ≤ b.objects) (shape : PrimitiveShape v)
    (model : Expressions.ModelRows v (estimates v b) (schema v) target.unfold
      (Clafer.Behavioral.Structural.observed (SemanticsBridge.BehavioralStructural.interpret v.core)
        (completeTrace v p source)) rep.labels)
    (facts : ∀ t f, f ∈ stateFacts v → f.Holds (schema v) b.bitwidth target.unfold [] t)
    (valid : Clafer.Behavioral.Structural.Valid (SemanticsBridge.BehavioralStructural.interpret v.core)
      (completeTrace v p source))
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (decl : target.unfold.Declarations (schemaFor v table caps))
    (liveness : ∀ f ∈ staticLivenessFacts v table caps, f.Holds (schema v) b.bitwidth target.unfold [] 0)
    (intRef : ∀ f ∈ staticIntRefFacts v table caps, f.Holds (schema v) b.bitwidth target.unfold [] 0)
    (scalarFits : ∀ u (x : Fin o), Backend.Alloy.fitsInt b.bitwidth (source.valuesAt u)[x] = true)
    (primitiveMetadata : ∀ d, integerDeclaration v d = true →
      IR.Behavioral.Modifiers.effective v table d = [])
    (results : List Formula)
    (success : (compiledObligations v table caps).mapM
        (fun item => attached v b fuel (placement v item.1) item.2) = .ok results)
    (holds : ∀ f ∈ results, f.Holds (schema v) b.bitwidth target.unfold [] 0) :
    Clafer.Behavioral.Modifiers.Holds (SemanticsBridge.BehavioralStructural.interpret v.core)
      (completeTrace v p source) (SemanticsBridge.Behavioral.Modifiers.declared table) := by
  have items := (rep.compiled_modifiers_items b fuel p primitive capacity shape model facts table caps
    primitiveMetadata results success).mp holds
  have itemMem : ∀ d m item, m ∈ IR.Behavioral.Modifiers.effective v table d →
      item ∈ compiledModifierExpansions v table d caps m → SourceModifierItem v p source item := by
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
    · cases hs : staticFinalHeads v table d caps with
      | true => exact rep.staticFinalHeads_sound table caps p b.bitwidth ordinary decl liveness valid d hs
      | false =>
        have hs' : (staticChainTable v table caps)[d] = false := hs
        exact (sourceModifierItem_finalHeads v p source valid d).mp
          (itemMem d .final _ hm (by simp [compiledModifierExpansions, compiledModifierExpansionsWith, hs']))
    · cases hs : staticFinalRef v table d caps with
      | true =>
        exact rep.staticFinalRef_sound table caps p primitive b.bitwidth positive small shape
          ordinary decl intRef scalarFits valid d hs
      | false =>
        have hs' : staticFinalRefWith v table (staticChainTable v table caps) d = false := hs
        exact (sourceModifierItem_finalRef v p source valid d).mp
          (itemMem d .final _ hm (by simp [compiledModifierExpansions, compiledModifierExpansionsWith, hs']))
  · intro heff
    have hm := (SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .finalref).mpr heff
    cases hs : staticFinalRef v table d caps with
    | true =>
      exact rep.staticFinalRef_sound table caps p primitive b.bitwidth positive small shape
        ordinary decl intRef scalarFits valid d hs
    | false =>
      have hs' : staticFinalRefWith v table (staticChainTable v table caps) d = false := hs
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
    (caps : Vector (Option Nat) k)
    (primitiveMetadata : ∀ d, integerDeclaration v d = true →
      IR.Behavioral.Modifiers.effective v table d = [])
    (results : List Formula)
    (success : (compiledObligations v table caps).mapM
        (fun item => attached v b fuel (placement v item.1) item.2) = .ok results)
    (sourceModifiers : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core)
      (completeTrace v p source) (SemanticsBridge.Behavioral.Modifiers.declared table)) :
    ∀ f ∈ results, f.Holds (schema v) b.bitwidth target.unfold [] 0 := by
  have allItems := (modifierExpansions_source v table completeIntegers
    (completeTrace v p source) valid).mpr sourceModifiers
  exact (rep.compiled_modifiers_items b fuel p primitive capacity shape model facts table caps
    primitiveMetadata results success).mpr
    (fun item hm => allItems item (compiledObligations_subset v table caps item hm))

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Completeness of `schemaFor` declarations for an encoded source witness.
Uses `staticChain_always_live` (covering both `final` chains and
pigeonhole-saturated mandatory children under `WithinScope`) to discharge both
static liveness (`allStatic`) and static object reference fields (`staticRefField`). -/
theorem encode_declarations_schemaFor (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k) (p : Fin k)
    (source : ObservedLasso k o steps)
    (base : (encode source).unfold.Declarations (schema v))
    (ordinary : ∀ x : Fin o, integerDeclaration v source.objects.identities.directType[x] = false)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source)
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (hscope : Clafer.Behavioral.TraceSystem.WithinScope
      (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore
      (completeTrace v p source) (fun d => caps[d])) :
    (encode source).unfold.Declarations (schemaFor v table caps) := by
  refine ⟨base.1, base.2.1, base.2.2.1, ?_, base.2.2.2.2⟩
  intro i hi t row
  match i with
  | 0 => exact base.2.2.2.1 0 rfl t row
  | 1 =>
    have hAll : allStatic v table caps = true := by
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
      have halways := staticChain_always_live v table caps (completeTrace v p source)
        valid hmod hscope c hcStatic (Sum.inl x) hanc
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
          !staticRefFieldWith v table (staticChainTable v table caps) d)[n]? = none :=
        List.getElem?_eq_none (by simp; omega)
      simp [schemaFor, hnone] at hi
    let d : Fin k := ⟨n, hlt⟩
    have hsf : staticRefField v table d caps = true := by
      simpa [schemaFor, staticRefField, d, hlt] using hi
    have hsc : staticChain v table d caps = true := by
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
    have href_iff (x y : Fin o) :
        (d, x, y) ∈ (source.objects.at t).references ↔
        (d, x, y) ∈ (source.objects.at 0).references := by
      have transfer : ∀ u w, (d, x, y) ∈ (source.objects.at u).references →
          (d, x, y) ∈ (source.objects.at w).references := by
        intro u w hu
        have htyped := (valid.states u).typed.2 d (Sum.inl x) (Sum.inl y) hu
        have hx_head : Sum.inl x ∈ ((completeTrace v p source).raw (Sets.model v) u).head d := htyped.1
        have hx_all : ∀ j, Sum.inl x ∈ (completeTrace v p source).live j :=
          staticChain_always_live v table caps (completeTrace v p source)
            valid hmod hscope d hsc (Sum.inl x) hx_head.2 ⟨u, hx_head.1⟩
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
    (caps : Vector (Option Nat) k)
    (p : Fin k) (w : Nat)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source)
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (hscope : Clafer.Behavioral.TraceSystem.WithinScope
      (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore
      (completeTrace v p source) (fun d => caps[d]))
    (f : Formula) (member : f ∈ staticLivenessFacts v table caps) :
    f.Holds (schema v) w target.unfold [] 0 := by
  unfold staticLivenessFacts at member
  dsimp only at member
  split at member
  · have eq := List.mem_singleton.mp member
    subst f
    apply (always_holds (.equal _ _)).mpr
    intro t _ row
    have hpool_t := staticPool_meaning rep table caps w [] t
    have hlive_t1 : Relations.Unary rep.label {y : Fin o | (source.objects.at (t + 1)).live[y] = true}
        ((Rel.prime (live v)).eval (schema v) w target.unfold [] t) := by
      rw [prime_eval]
      exact rep.live_meaning w [] (t + 1)
    have hinter_t := Relations.unary_inter rep.label_injective
      (staticPool_term v table caps) (live_term v) hpool_t (rep.live_meaning w [] t)
    have hinter_t1 := Relations.unary_inter rep.label_injective
      (staticPool_term v table caps) (.prime (live_term v)) hpool_t hlive_t1
    change row ∈ ((staticPool v table caps).inter (live v)).eval (schema v) w target.unfold [] t ↔
      row ∈ ((staticPool v table caps).inter (.prime (live v))).eval (schema v) w target.unfold [] t
    rw [hinter_t, hinter_t1]
    have step (u j : Nat) (x : Fin o)
        (hpool : isStaticConcreteWith v (staticChainTable v table caps)
          source.objects.identities.directType[x] = true)
        (hlive : (source.objects.at u).live[x] = true) :
        (source.objects.at j).live[x] = true := by
      unfold isStaticConcreteWith at hpool
      simp only [Bool.and_eq_true] at hpool
      obtain ⟨d, hancMem, hsc⟩ := List.any_eq_true.mp hpool.2
      have hanc := SemanticsBridge.BehavioralStructural.ancestor_sound
        v.checked.2.1 v.checked.1.2.2.2.2.1 hancMem
      exact staticChain_always_live v table caps (completeTrace v p source)
        valid hmod hscope d hsc (Sum.inl x) hanc ⟨u, hlive⟩ j
    constructor
    · rintro ⟨x, ⟨hpool, hlive⟩, rfl⟩
      exact ⟨x, ⟨hpool, step t (t + 1) x hpool hlive⟩, rfl⟩
    · rintro ⟨x, ⟨hpool, hlive⟩, rfl⟩
      exact ⟨x, ⟨hpool, step (t + 1) t x hpool hlive⟩, rfl⟩
  · contradiction

private theorem owner_ancestor {m : Clafer.Behavioral.Structural.Core k} {d owner : Fin k}
    (h : Clafer.Behavioral.InheritedReference.Owner m.family d owner) :
    m.toEffectiveCore.Ancestor d owner := by
  induction h with
  | declared _ => exact .refl
  | inherited _ hsuper _ ih => exact .head hsuper ih

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Completeness of `staticIntRefFacts` for an encoded source witness.
Hidden scalar values on never-live occurrences remain unconstrained because the
emitted invariant restricts to `staticIntRefPool & live`. -/
theorem TraceRep.staticIntRefFacts_complete {v : IR.BehavioralStructural.Validated k}
    {source : ObservedLasso k o steps} {target : Lasso}
    (rep : TraceRep v source target) (table : Vector (List Surface.Modifiers.Modifier) k)
    (caps : Vector (Option Nat) k)
    (p : Fin k) (primitive : (v.core.structural.get p).origin = .integer)
    (w : Nat) (positive : 0 < w) (small : w ≤ 16)
    (scalarFits : ∀ u (x : Fin o), Backend.Alloy.fitsInt w (source.valuesAt u)[x] = true)
    (valid : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source))
    (hmod : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source)
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (hscope : Clafer.Behavioral.TraceSystem.WithinScope
      (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore
      (completeTrace v p source) (fun d => caps[d]))
    (f : Formula) (member : f ∈ staticIntRefFacts v table caps) :
    f.Holds (schema v) w target.unfold [] 0 := by
  unfold staticIntRefFacts at member
  dsimp only at member
  split at member
  · have eq := List.mem_singleton.mp member
    subst f
    apply (always_holds (.equal _ _)).mpr
    intro t _
    apply (staticIntRef_step_iff rep table caps w positive small scalarFits t).mpr
    intro x hpool hlive_t
    unfold isStaticIntRefConcreteWith at hpool
    simp only [Bool.and_eq_true] at hpool
    obtain ⟨d, hancMem, hdecl⟩ := List.any_eq_true.mp hpool.2
    have hanc : (Sets.model v).Ancestor source.objects.identities.directType[x] d :=
      SemanticsBridge.BehavioralStructural.ancestor_sound
        v.checked.2.1 v.checked.1.2.2.2.2.1 hancMem
    unfold staticIntRefDeclWith at hdecl
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hdecl
    have hsc : staticChain v table d caps = true := hdecl.1.1
    have hfinRef : Clafer.Behavioral.Modifiers.FinalRef
        (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source) d := by
      rcases hdecl.1.2 with hf | hfr
      · exact ((hmod d).2.1 ((SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .final).mp
          ((hasEffectiveModifier_iff v table d .final).mp hf))).2
      · exact (hmod d).2.2.1 ((SemanticsBridge.Behavioral.Modifiers.effective_agrees v table d .finalref).mp
          ((hasEffectiveModifier_iff v table d .finalref).mp hfr))
    cases hown : v.analysis.referenceOwners[d] with
    | none => simp [hown] at hdecl
    | some owner =>
      simp only [hown] at hdecl
      cases ht : (v.core.structural.get owner).reference.target with
      | none => simp [ht] at hdecl
      | some targetDecl =>
        simp only [ht] at hdecl
        have htp : p = targetDecl := ((integerDeclaration_eq v p primitive targetDecl).mp hdecl.2).symm
        rcases htp with rfl
        have howner := SemanticsBridge.BehavioralStructural.owner_sound
          v.checked.2.1 v.checked.1.2.2.2.2.1 hown
        have hlive_t1 : Sum.inl x ∈ (completeTrace v p source).live (t + 1) :=
          staticChain_always_live v table caps (completeTrace v p source)
            valid hmod hscope d hsc (Sum.inl x) hanc ⟨t, hlive_t⟩ (t + 1)
        have hstab := hfinRef (Sum.inl x) hanc
        rw [Clafer.Behavioral.Modifiers.stable_iff_adjacent] at hstab
        have hstab_t := hstab t hlive_t hlive_t1
        have hanc_own : (Sets.model v).Ancestor source.objects.identities.directType[x] owner :=
          Relation.ReflTransGen.trans hanc (owner_ancestor howner)
        have hmem_t : Sum.inr (source.valuesAt t)[x] ∈ {z | (Clafer.Behavioral.Structural.current
            (SemanticsBridge.BehavioralStructural.interpret v.core)
            (completeTrace v p source) t).deref d (Sum.inl x) z} := by
          simp only [Set.mem_ofPred_eq, Clafer.Behavioral.Structural.current,
            Clafer.Behavioral.Structural.observed, Clafer.Behavioral.Trace.raw]
          rw [Clafer.Behavioral.InheritedReference.deref_owner howner]
          exact ⟨⟨hlive_t, hanc⟩, ht, hlive_t, hanc_own, rfl⟩
        rw [hstab_t] at hmem_t
        simp only [Set.mem_ofPred_eq, Clafer.Behavioral.Structural.current,
          Clafer.Behavioral.Structural.observed, Clafer.Behavioral.Trace.raw] at hmem_t
        rw [Clafer.Behavioral.InheritedReference.deref_owner howner] at hmem_t
        exact hmem_t.2.2.2.2.symm
  · contradiction

end ClaferCompiler.Correctness.Behavioral.Full
