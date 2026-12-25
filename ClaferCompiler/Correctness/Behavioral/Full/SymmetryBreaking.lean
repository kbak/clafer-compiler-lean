module

public import ClaferCompiler.Correctness.Behavioral.Full.SymmetryPruning
public import Clafer.Behavioral.SymmetryBreaking

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full
open IR.BehavioralStructural

/-! ## Attaching symmetry slot subsignatures to an encoded lasso -/

def attachSymmetrySlots (base : Lasso) (extra : List (List Nat)) : Lasso where
  inventory := base.inventory
  frames := base.frames.map fun f => { f with signatures := f.signatures ++ extra }
  loop := base.loop
  nonempty := by simpa using base.nonempty
  loopValid := by simpa using base.loopValid

@[simp] theorem attachSymmetrySlots_index (base : Lasso) (extra : List (List Nat)) (t : Nat) :
    (attachSymmetrySlots base extra).index t = base.index t := by
  simp [Lasso.index, attachSymmetrySlots]

theorem attachSymmetrySlots_unfold_state (base : Lasso) (extra : List (List Nat)) (t : Nat) :
    (attachSymmetrySlots base extra).unfold.state t =
      { base.unfold.state t with signatures := (base.unfold.state t).signatures ++ extra } := by
  change (attachSymmetrySlots base extra).frames[(attachSymmetrySlots base extra).index t]?.getD _ = _
  rw [attachSymmetrySlots_index]
  simp only [attachSymmetrySlots, List.getElem?_map]
  cases h : base.frames[base.index t]? with
  | none =>
    have := List.getElem?_eq_none_iff.mp h
    have := base.index_lt t
    omega
  | some fr =>
    change { fr with signatures := fr.signatures ++ extra } = _
    simp [Lasso.unfold, h]

theorem eraseSymmetrySlots_attachSymmetrySlots (source : ObservedLasso k o steps)
    (extra : List (List Nat)) :
    eraseSymmetrySlots k (attachSymmetrySlots (encode source) extra) = encode source := by
  cases h : encode source with
  | mk inv frs lp hne hlv =>
    have hfrLen : ∀ fr ∈ frs, fr.signatures.length = k + 1 := by
      intro fr hfr
      have hfrs : frs = (List.finRange steps).map (fun t =>
          encodeState source.objects.identities source.objects.frames[t] source.values[t]) := by
        simpa [encode] using congrArg Lasso.frames h.symm
      rw [hfrs] at hfr
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hfr
      simp [encodeState]
    simp only [eraseSymmetrySlots, attachSymmetrySlots, List.map_map]
    congr 1
    rw [List.map_congr_left (g := id) (fun fr hfr => by
      have hl := hfrLen fr hfr
      change { fr with signatures := (fr.signatures ++ extra).take (k + 1) } = fr
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]),
      List.map_id]

theorem attachSymmetrySlots_baseAgrees (source : ObservedLasso k o steps)
    (extra : List (List Nat)) :
    TraceBaseAgrees (k + 1) (encode source).unfold
      (attachSymmetrySlots (encode source) extra).unfold := by
  have h := eraseSymmetrySlots_baseAgrees k (attachSymmetrySlots (encode source) extra)
  rwa [eraseSymmetrySlots_attachSymmetrySlots] at h

theorem attachSymmetrySlots_fits (source : ObservedLasso k o steps) (extra : List (List Nat))
    (cmd : Command) (hfit : (encode source).Fits cmd) :
    (attachSymmetrySlots (encode source) extra).Fits cmd := by
  simpa [Lasso.Fits, attachSymmetrySlots] using hfit

/-! ## Plan layout, offsets, and slot lookup lemmas -/

theorem foldl_add_init {α : Type*} (f : α → Nat) (l : List α) (a : Nat) :
    l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + f x), ih (f x), Nat.add_assoc]

theorem totalSlotCount_cons (e : SymmetryEntry k) (es : List (SymmetryEntry k)) :
    totalSlotCount (e :: es) = e.slotCount + totalSlotCount es := by
  unfold totalSlotCount
  simp only [List.foldl_cons, Nat.zero_add]
  exact foldl_add_init SymmetryEntry.slotCount es e.slotCount

theorem flatMap_length_eq_totalSlotCount {α : Type*} (f : SymmetryEntry k → List α)
    (plan : List (SymmetryEntry k)) (hlen : ∀ e ∈ plan, (f e).length = e.slotCount) :
    (plan.flatMap f).length = totalSlotCount plan := by
  induction plan with
  | nil => simp [totalSlotCount]
  | cons e es ih =>
    rw [List.flatMap_cons, List.length_append, hlen e List.mem_cons_self, totalSlotCount_cons,
      ih (fun e' he' => hlen e' (List.mem_cons_of_mem _ he'))]

theorem entrySignatures_length_total (plan : List (SymmetryEntry k)) :
    (plan.flatMap entrySignatures).length = totalSlotCount plan :=
  flatMap_length_eq_totalSlotCount entrySignatures plan (fun _ _ => by simp [entrySignatures])

def PlanOffsets (nextSig : Nat) (plan : List (SymmetryEntry k)) : Prop :=
  (List.rec (motive := fun _ => Nat → Prop)
    (fun _ => True)
    (fun e _ recur n => e.startSig = n ∧ recur (n + e.slotCount))
    plan) nextSig

theorem buildSymmetryPlan_planOffsets (v : Validated k) (chain : Vector Bool k) (b : Bounds)
    (nextSig : Nat) (ds : List (Fin k)) :
    PlanOffsets nextSig (buildSymmetryPlan v chain b nextSig ds) := by
  induction ds generalizing nextSig with
  | nil => trivial
  | cons d ds ih =>
    simp only [buildSymmetryPlan, List.foldr_cons]
    cases classifyDecl v chain b d with
    | none => exact ih nextSig
    | some kind => exact ⟨rfl, ih (nextSig + kind.slotCount)⟩

theorem buildSymmetryPlan_decl_mem (v : Validated k) (chain : Vector Bool k) (b : Bounds)
    (nextSig : Nat) (ds : List (Fin k)) (e : SymmetryEntry k)
    (he : e ∈ buildSymmetryPlan v chain b nextSig ds) : e.decl ∈ ds := by
  induction ds generalizing nextSig with
  | nil => simp [buildSymmetryPlan] at he
  | cons d ds ih =>
    simp only [buildSymmetryPlan, List.foldr_cons] at he
    cases hc : classifyDecl v chain b d with
    | none =>
      simp only [hc] at he
      exact List.mem_cons_of_mem d (ih nextSig he)
    | some kind =>
      simp only [hc, List.mem_cons] at he
      rcases he with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem d (ih _ htail)

theorem buildSymmetryPlan_decls_nodup (v : Validated k) (chain : Vector Bool k) (b : Bounds)
    (nextSig : Nat) (ds : List (Fin k)) (hnodup : ds.Nodup) :
    ((buildSymmetryPlan v chain b nextSig ds).map (·.decl)).Nodup := by
  induction ds generalizing nextSig with
  | nil => simp [buildSymmetryPlan]
  | cons d ds ih =>
    obtain ⟨hnotmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [buildSymmetryPlan, List.foldr_cons]
    cases classifyDecl v chain b d with
    | none => exact ih nextSig hnd
    | some kind =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih _ hnd⟩
      intro hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
      have hdin := buildSymmetryPlan_decl_mem v chain b _ ds e he
      rw [heq] at hdin
      exact hnotmem hdin

theorem symmetryPlan_decls_nodup (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds) :
    ((symmetryPlan v table b).map (·.decl)).Nodup :=
  buildSymmetryPlan_decls_nodup v (staticChainTable v table) b (k + 1) (List.finRange k)
    (List.nodup_finRange k)

theorem symmetryPlan_entry_unique (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    {e₁ e₂ : SymmetryEntry k} (h1 : e₁ ∈ symmetryPlan v table b)
    (h2 : e₂ ∈ symmetryPlan v table b) (hdecl : e₁.decl = e₂.decl) : e₁ = e₂ := by
  have hnd := symmetryPlan_decls_nodup v table b
  have aux : ∀ (l : List (SymmetryEntry k)), (l.map (·.decl)).Nodup →
      ∀ x ∈ l, ∀ y ∈ l, x.decl = y.decl → x = y := by
    intro l
    induction l with
    | nil => intro _ _ hx; cases hx
    | cons a as ih =>
      intro hnd x hx y hy hdeq
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
      · rfl
      · exact absurd (List.mem_map.mpr ⟨y, hy', hdeq.symm⟩) hnot
      · exact absurd (List.mem_map.mpr ⟨x, hx', hdeq⟩) hnot
      · exact ih hnd' x hx' y hy' hdeq
  exact aux (symmetryPlan v table b) hnd e₁ h1 e₂ h2 hdecl

theorem buildSymmetryPlan_mem_classify (v : Validated k) (chain : Vector Bool k) (b : Bounds)
    (nextSig : Nat) (ds : List (Fin k)) (e : SymmetryEntry k)
    (he : e ∈ buildSymmetryPlan v chain b nextSig ds) :
    classifyDecl v chain b e.decl = some e.kind := by
  induction ds generalizing nextSig with
  | nil => simp [buildSymmetryPlan] at he
  | cons d ds ih =>
    simp only [buildSymmetryPlan, List.foldr_cons] at he
    cases hc : classifyDecl v chain b d with
    | none =>
      simp only [hc] at he
      exact ih nextSig he
    | some kind =>
      simp only [hc, List.mem_cons] at he
      rcases he with rfl | htail
      · exact hc
      · exact ih _ htail

theorem planOffsets_bounds {nextSig : Nat} {plan : List (SymmetryEntry k)}
    (hoff : PlanOffsets nextSig plan) {e : SymmetryEntry k} (he : e ∈ plan) :
    nextSig ≤ e.startSig ∧ e.startSig + e.slotCount ≤ nextSig + totalSlotCount plan := by
  induction plan generalizing nextSig with
  | nil => cases he
  | cons a as ih =>
    obtain ⟨hstart, hoff'⟩ := hoff
    rw [totalSlotCount_cons]
    rcases List.mem_cons.mp he with rfl | htail
    · omega
    · obtain ⟨h1, h2⟩ := ih hoff' htail
      omega

theorem planOffsets_flatMap_getElem? {α : Type*} (f : SymmetryEntry k → List α)
    {nextSig : Nat} {plan : List (SymmetryEntry k)}
    (hoff : PlanOffsets nextSig plan)
    (hlen : ∀ e ∈ plan, (f e).length = e.slotCount)
    {e : SymmetryEntry k} (he : e ∈ plan) {r : Nat} (hr : r < e.slotCount) :
    (plan.flatMap f)[e.startSig - nextSig + r]? = (f e)[r]? := by
  induction plan generalizing nextSig with
  | nil => cases he
  | cons a as ih =>
    obtain ⟨hstart, hoff'⟩ := hoff
    have hfa : (f a).length = a.slotCount := hlen a List.mem_cons_self
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp he with rfl | htail
    · rw [hstart, Nat.sub_self, Nat.zero_add, List.getElem?_append_left (by omega)]
    · obtain ⟨hge, _⟩ := planOffsets_bounds hoff' htail
      rw [List.getElem?_append_right (by omega)]
      have hidx : e.startSig - nextSig + r - (f a).length = e.startSig - (nextSig + a.slotCount) + r := by
        omega
      rw [hidx]
      exact ih hoff' (fun e' he' => hlen e' (List.mem_cons_of_mem _ he')) htail

theorem planOffsets_lookup {α : Type*} (f : SymmetryEntry k → List α)
    {nextSig : Nat} {plan : List (SymmetryEntry k)}
    (hoff : PlanOffsets nextSig plan)
    (hlen : ∀ e ∈ plan, (f e).length = e.slotCount)
    {idx : Nat} (hidx : idx < totalSlotCount plan) :
    ∃ (e : SymmetryEntry k) (r : Nat),
      e ∈ plan ∧ r < e.slotCount ∧ nextSig + idx = e.startSig + r ∧
      (plan.flatMap f)[idx]? = (f e)[r]? ∧
      (plan.flatMap entrySignatures)[idx]? =
        some { parent := some (signatureId e.decl), multiplicity := .lone } := by
  induction plan generalizing nextSig idx with
  | nil => simp [totalSlotCount] at hidx
  | cons a as ih =>
    obtain ⟨hstart, hoff'⟩ := hoff
    rw [totalSlotCount_cons] at hidx
    have hfa : (f a).length = a.slotCount := hlen a List.mem_cons_self
    have hea : (entrySignatures a).length = a.slotCount := by simp [entrySignatures]
    by_cases hlt : idx < a.slotCount
    · refine ⟨a, idx, List.mem_cons_self, hlt, by omega, ?_, ?_⟩
      · rw [List.flatMap_cons, List.getElem?_append_left (by omega)]
      · rw [List.flatMap_cons, List.getElem?_append_left (by omega), entrySignatures,
          List.getElem?_replicate]
        simp [hlt]
    · obtain ⟨e, r, he, hr, hpos, hgetF, hgetS⟩ :=
        ih hoff' (fun e' he' => hlen e' (List.mem_cons_of_mem _ he')) (idx := idx - a.slotCount) (by omega)
      refine ⟨e, r, List.mem_cons_of_mem _ he, hr, by omega, ?_, ?_⟩
      · rw [List.flatMap_cons, List.getElem?_append_right (by omega), hfa]
        exact hgetF
      · rw [List.flatMap_cons, List.getElem?_append_right (by omega), hea]
        exact hgetS

/-! ## Generic `EntrySlots` interface and `attachSymmetrySlots` preservation -/

structure EntrySlots (source : ObservedLasso k o steps) (e : SymmetryEntry k) where
  slots : List (List Nat)
  length_eq : slots.length = e.slotCount
  card_le_one : ∀ s ∈ slots, s.length ≤ 1
  subset_pool : ∀ s ∈ slots, ∀ a ∈ s,
    a ∈ ((List.finRange o).filter fun x => source.objects.identities.directType[x] == e.decl).map
      (fun x => source.objects.identities.ids[x])
  covers_pool : ∀ a,
    a ∈ ((List.finRange o).filter fun x => source.objects.identities.directType[x] == e.decl).map
      (fun x => source.objects.identities.ids[x]) →
    ∃ r < slots.length, a ∈ slots[r]?.getD []
  disjoint_slots : ∀ r₁ r₂, r₁ < slots.length → r₂ < slots.length → r₁ ≠ r₂ →
    ∀ a, a ∈ slots[r₁]?.getD [] → a ∉ slots[r₂]?.getD []

private theorem eraseDups_length_eq_of_le_one {α : Type*} [BEq α] [LawfulBEq α] (s : List α)
    (hle : s.length ≤ 1) : s.eraseDups.length = s.length := by
  cases s with
  | nil => rfl
  | cons a tl =>
    cases tl with
    | nil => rfl
    | cons _ _ => simp at hle

private theorem base_sig_parent_lt {v : Validated k}
    {table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k}
    {caps : Vector (Option Nat) k}
    {id : Nat} {decl : Backend.Alloy.Signature}
    (hget : (schemaFor v table caps).declarations.signatures[id]? = some decl) :
    (id = 0 ∧ decl.parent = none ∧ decl.isAbstract = true) ∨
    (1 ≤ id ∧ id < k + 1 ∧ decl.parent = some 0 ∧ decl.isAbstract = false) := by
  cases id with
  | zero =>
    left
    simp only [schemaFor, schema, List.getElem?_cons_zero, Option.some.injEq] at hget
    subst decl; exact ⟨rfl, rfl, rfl⟩
  | succ m =>
    right
    have hlt : m + 1 < k + 1 := by
      have := (List.getElem?_eq_some_iff.mp hget).1
      simp only [schemaFor, schema, List.length_cons, List.length_map, List.length_finRange] at this
      omega
    have hmemTail := List.mem_of_getElem? (by
      simpa only [schemaFor, schema, List.getElem?_cons_succ] using hget)
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hmemTail
    exact ⟨by omega, hlt, rfl, rfl⟩

open Classical in
def slotsFor {source : ObservedLasso k o steps} (plan : List (SymmetryEntry k))
    (assign : ∀ e : SymmetryEntry k, e ∈ plan → EntrySlots source e)
    (e' : SymmetryEntry k) : List (List Nat) :=
  if h : e' ∈ plan then (assign e' h).slots else List.replicate e'.slotCount []

theorem slotsFor_mem {source : ObservedLasso k o steps} {plan : List (SymmetryEntry k)}
    (assign : ∀ e : SymmetryEntry k, e ∈ plan → EntrySlots source e)
    {e : SymmetryEntry k} (he : e ∈ plan) :
    slotsFor plan assign e = (assign e he).slots := by
  simp [slotsFor, he]

theorem slotsFor_length {source : ObservedLasso k o steps} {plan : List (SymmetryEntry k)}
    (assign : ∀ e : SymmetryEntry k, e ∈ plan → EntrySlots source e)
    {e : SymmetryEntry k} (he : e ∈ plan) :
    (slotsFor plan assign e).length = e.slotCount := by
  rw [slotsFor_mem assign he]
  exact (assign e he).length_eq

theorem attachSymmetrySlots_slot_getElem? (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (source : ObservedLasso k o steps)
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source e)
    (t : Nat) {e : SymmetryEntry k} (he : e ∈ symmetryPlan v table b) {r : Nat} (hr : r < e.slotCount) :
    let plan := symmetryPlan v table b
    let extra := plan.flatMap (slotsFor plan assign)
    ((attachSymmetrySlots (encode source) extra).unfold.state t).signatures[e.startSig + r]?.getD [] =
      (assign e he).slots[r]?.getD [] := by
  intro plan extra
  have hoff : PlanOffsets (k + 1) plan :=
    buildSymmetryPlan_planOffsets v (staticChainTable v table) b (k + 1) (List.finRange k)
  have hlenS : ∀ e' ∈ plan, (slotsFor plan assign e').length = e'.slotCount :=
    fun _ he' => slotsFor_length assign he'
  have hbaseLen : ((encode source).unfold.state t).signatures.length = k + 1 := by
    simp [encode_unfold, encodeState]
  obtain ⟨hge, _⟩ := planOffsets_bounds hoff he
  rw [attachSymmetrySlots_unfold_state]
  change (((encode source).unfold.state t).signatures ++ extra)[e.startSig + r]?.getD [] = _
  rw [List.getElem?_append_right (by omega), hbaseLen]
  have hidx : e.startSig + r - (k + 1) = e.startSig - (k + 1) + r := by omega
  rw [hidx, planOffsets_flatMap_getElem? (slotsFor plan assign) hoff hlenS he hr, slotsFor_mem assign he]

-- [proof->req~compiler-full-behavioral-correctness~1]
theorem attachSymmetrySlots_declarations (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (source : ObservedLasso k o steps)
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source e)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (hBaseDecl : (encode source).unfold.Declarations (schemaFor v table caps)) :
    let plan := symmetryPlan v table b
    let extra := plan.flatMap (slotsFor plan assign)
    (attachSymmetrySlots (encode source) extra).unfold.Declarations (symmetrySchema v table plan caps) := by
  intro plan extra
  have hoff : PlanOffsets (k + 1) plan :=
    buildSymmetryPlan_planOffsets v (staticChainTable v table) b (k + 1) (List.finRange k)
  have hext := extendedSchema_symmetrySchema v table plan caps
  have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hlenS : ∀ e' ∈ plan, (slotsFor plan assign e').length = e'.slotCount :=
    fun _ he' => slotsFor_length assign he'
  have hextraLen : extra.length = totalSlotCount plan :=
    flatMap_length_eq_totalSlotCount (slotsFor plan assign) plan hlenS
  have hextLen : (symmetrySchema v table plan caps).declarations.signatures.length =
      (k + 1) + totalSlotCount plan := by
    change (List.map _ (schemaFor v table caps).declarations.signatures.zipIdx ++ plan.flatMap entrySignatures).length = _
    rw [List.length_append, List.length_map, List.length_zipIdx, hbaseLen, entrySignatures_length_total]
  have hbaseStLen : ∀ t, ((encode source).unfold.state t).signatures.length = k + 1 := by
    intro t; simp [encode_unfold, encodeState]
  have hbaseStConst : ∀ t u, ((encode source).unfold.state t).signatures =
      ((encode source).unfold.state u).signatures := by
    intro t u; simp [encode_unfold, encodeState]
  have hstAt : ∀ t, (attachSymmetrySlots (encode source) extra).unfold.state t =
      { (encode source).unfold.state t with
        signatures := ((encode source).unfold.state t).signatures ++ extra } :=
    attachSymmetrySlots_unfold_state (encode source) extra
  have hsigBase : ∀ t i, i < k + 1 →
      ((attachSymmetrySlots (encode source) extra).unfold.state t).signatures[i]? =
        ((encode source).unfold.state t).signatures[i]? := by
    intro t i hi
    rw [hstAt t]
    exact List.getElem?_append_left (by rw [hbaseStLen t]; exact hi)
  have hsigConst : ∀ t u, ((attachSymmetrySlots (encode source) extra).unfold.state t).signatures =
      ((attachSymmetrySlots (encode source) extra).unfold.state u).signatures := by
    intro t u
    rw [hstAt t, hstAt u]
    exact congrArg (· ++ extra) (hbaseStConst t u)
  have hbaseSigsDecl : ∀ t,
      ((attachSymmetrySlots (encode source) extra).unfold.state t).wellFormed
          (symmetrySchema v table plan caps).declarations = true ∧
      ((attachSymmetrySlots (encode source) extra).unfold.state t).declarations
          (symmetrySchema v table plan caps).declarations = true ∧
      ∀ xs ∈ ((attachSymmetrySlots (encode source) extra).unfold.state t).signatures,
        ∀ x ∈ xs, x ∈ (attachSymmetrySlots (encode source) extra).unfold.inventory := by
    intro t
    obtain ⟨hwfBase, hdeclBase, hinvBase⟩ := hBaseDecl.2.1 t
    refine ⟨?_, ?_, ?_⟩
    · -- `wellFormed`
      simp only [Backend.Alloy.Instance.wellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwfBase ⊢
      rw [hstAt t]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change (((encode source).unfold.state t).signatures ++ extra).length = _
        rw [List.length_append, hbaseStLen t, hextraLen, hextLen]
      · exact hwfBase.1.1.2
      · intro xs hxs
        rcases List.mem_append.mp hxs with hbase | hex
        · exact hwfBase.1.2 xs hbase
        · obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp hex
          rw [slotsFor_mem assign he] at hs
          exact eraseDups_length_eq_of_le_one xs ((assign e he).card_le_one xs hs)
      · exact hwfBase.2
    · -- `declarations`
      simp only [Backend.Alloy.Instance.declarations, Bool.and_eq_true, List.all_eq_true] at hdeclBase ⊢
      obtain ⟨hsigBaseDecl, hfldBaseDecl⟩ := hdeclBase
      constructor
      · intro pair hpair
        obtain ⟨decl, id⟩ := pair
        have hz := List.mem_zipIdx hpair
        simp only [Nat.zero_add, Nat.sub_zero] at hz
        have hidLt : id < (symmetrySchema v table plan caps).declarations.signatures.length := hz.2.1
        have hdeclGet : (symmetrySchema v table plan caps).declarations.signatures[id]? = some decl := by
          rw [List.getElem?_eq_getElem hidLt]; exact congrArg some hz.2.2.symm
        rw [sigDecl_row_iff]
        by_cases hbaseId : id < k + 1
        · -- Base signature `0..k`
          have hbaseId' : id < (schemaFor v table caps).declarations.signatures.length := by omega
          let bDecl := (schemaFor v table caps).declarations.signatures[id]
          have hbMem : (bDecl, id) ∈ (schemaFor v table caps).declarations.signatures.zipIdx :=
            List.mem_of_getElem? (i := id) (by simp [hbaseId', bDecl])
          have hbRow := hsigBaseDecl (bDecl, id) hbMem
          rw [sigDecl_row_iff] at hbRow
          obtain ⟨⟨⟨hIncB, hCovB⟩, hDisjB⟩, hMultB⟩ := hbRow
          have hparEq : decl.parent = bDecl.parent := by
            have h := hext.base_sig_parent id hbaseId'
            rw [hdeclGet, List.getElem?_eq_getElem hbaseId'] at h
            simpa [bDecl] using h
          have hmultEq : decl.multiplicity = bDecl.multiplicity := by
            have h := hext.base_sig_mult id hbaseId'
            rw [hdeclGet, List.getElem?_eq_getElem hbaseId'] at h
            simpa [bDecl] using h
          have hbaseKind := base_sig_parent_lt (List.getElem?_eq_getElem hbaseId')
          rw [hsigBase t id hbaseId]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · -- `included`
            rw [hparEq, Option.all_eq_true]
            intro p hp
            have hpLt : p < k + 1 := by
              rcases hbaseKind with ⟨_, hpn, _⟩ | ⟨_, _, hps, _⟩
              · rw [hpn] at hp; cases hp
              · rw [hps] at hp; cases hp; omega
            rw [hsigBase t p hpLt]
            rw [Option.all_eq_true] at hIncB
            exact hIncB p hp
          · -- `covered`
            rcases hbaseKind with ⟨hid0, _, hbAbs⟩ | ⟨hidGe, _, _, hbNotAbs⟩
            · -- `id = 0` (`Obj`)
              subst hid0
              have hbAbs' : bDecl.isAbstract = true := hbAbs
              have hAbs : decl.isAbstract = true := by
                have h := hext.base_sig_abstract 0 (by omega)
                  (by rw [List.getElem?_eq_getElem hbaseId']; exact congrArg some hbAbs)
                rw [hdeclGet] at h; simpa using h
              simp only [hAbs, Bool.not_true, Bool.false_or, Bool.or_eq_true]
              simp only [hbAbs', Bool.not_true, Bool.false_or, Bool.or_eq_true] at hCovB
              rcases hCovB with hEmpty | hAtomCov
              · left
                rw [List.isEmpty_iff] at hEmpty ⊢
                by_contra hne
                obtain ⟨ch, hch⟩ := List.exists_mem_of_ne_nil _ hne
                obtain ⟨⟨cs, cid⟩, hcsF, rfl⟩ := List.mem_map.mp hch
                obtain ⟨hcsZip, hcsPar⟩ := List.mem_filter.mp hcsF
                have hcsPar' : cs.parent = some 0 := beq_iff_eq.mp hcsPar
                have hcsZ := List.mem_zipIdx hcsZip
                simp only [Nat.zero_add, Nat.sub_zero] at hcsZ
                have hcidLt : cid < k + 1 := by
                  by_contra hge
                  have hgetC : (symmetrySchema v table plan caps).declarations.signatures[cid]? = some cs := by
                    rw [List.getElem?_eq_getElem hcsZ.2.1]; exact congrArg some hcsZ.2.2.symm
                  dsimp only [symmetrySchema] at hgetC
                  rw [List.getElem?_append_right (by simp [hbaseLen]; omega)] at hgetC
                  obtain ⟨e', _, hs'⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hgetC)
                  rw [entrySignatures, List.mem_replicate] at hs'
                  rcases hs' with ⟨_, rfl⟩
                  simp [signatureId] at hcsPar'
                have hpB := hext.base_sig_parent cid (by omega)
                rw [List.getElem?_eq_getElem hcsZ.2.1, ← hcsZ.2.2,
                  List.getElem?_eq_getElem (by omega : cid < (schemaFor v table caps).declarations.signatures.length)] at hpB
                have hcidLtB : cid < (schemaFor v table caps).declarations.signatures.length := by omega
                have hparB : ((schemaFor v table caps).declarations.signatures[cid]).parent = some 0 := by
                  simpa [hcsPar'] using hpB.symm
                have hmemB : cid ∈ ((schemaFor v table caps).declarations.signatures.zipIdx.filter
                    fun (child, _) => child.parent == some 0).map Prod.snd :=
                  List.mem_map.mpr ⟨((schemaFor v table caps).declarations.signatures[cid], cid),
                    List.mem_filter.mpr ⟨List.mem_of_getElem? (i := cid) (by simp [hbaseLen, hcidLt]),
                      by simp [hparB]⟩, rfl⟩
                rw [hEmpty] at hmemB
                exact List.not_mem_nil hmemB
              · right
                rw [List.all_eq_true]
                intro atom hatom
                have hrow := List.all_eq_true.mp hAtomCov atom hatom
                obtain ⟨cid, hcidMem, hcont⟩ := List.any_eq_true.mp hrow
                obtain ⟨⟨cs, cid'⟩, hcsF, rfl⟩ := List.mem_map.mp hcidMem
                obtain ⟨hcsZip, hcsPar⟩ := List.mem_filter.mp hcsF
                have hcsPar' : cs.parent = some 0 := beq_iff_eq.mp hcsPar
                have hcsZ := List.mem_zipIdx hcsZip
                simp only [Nat.zero_add, Nat.sub_zero] at hcsZ
                have hcidLt : cid' < k + 1 := by omega
                have hcidLtE : cid' < (symmetrySchema v table plan caps).declarations.signatures.length := by
                  have := hext.sigs_le; omega
                have hpE := hext.base_sig_parent cid' hcsZ.2.1
                rw [List.getElem?_eq_getElem hcidLtE, List.getElem?_eq_getElem hcsZ.2.1, ← hcsZ.2.2] at hpE
                have hparE : ((symmetrySchema v table plan caps).declarations.signatures[cid']).parent = some 0 := by
                  simpa [hcsPar'] using hpE
                refine List.any_eq_true.mpr ⟨cid', ?_, by rwa [hsigBase t cid' hcidLt]⟩
                refine List.mem_map.mpr ⟨((symmetrySchema v table plan caps).declarations.signatures[cid'], cid'),
                  List.mem_filter.mpr ⟨List.mem_of_getElem? (i := cid') (by simp [hcidLtE]),
                    by simp [hparE]⟩, rfl⟩
            · -- `id = 1 + d.val` (`directPool d`)
              cases hAbs : decl.isAbstract with
              | false => simp
              | true =>
                simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true]
                right
                have hplanAny : plan.any (fun e => signatureId e.decl == id) = true := by
                  dsimp only [symmetrySchema] at hdeclGet
                  rw [List.getElem?_append_left (by simp [hbaseLen]; omega), List.getElem?_map,
                    List.getElem?_zipIdx, List.getElem?_eq_getElem hbaseId'] at hdeclGet
                  simp only [Nat.zero_add, Option.map_some, Option.some.injEq] at hdeclGet
                  split at hdeclGet
                  · assumption
                  · have : ((schemaFor v table caps).declarations.signatures[id]).isAbstract = true := by
                      rw [hdeclGet]; exact hAbs
                    rw [hbNotAbs] at this; cases this
                obtain ⟨e, hePlan, hsigEq⟩ := List.any_eq_true.mp hplanAny
                have hidEq : id = signatureId e.decl := (beq_iff_eq.mp hsigEq).symm
                rw [List.all_eq_true]
                intro atom hatom
                rw [hidEq, encode_unfold, encode_direct] at hatom
                obtain ⟨r, hr, hmemSlot⟩ := (assign e hePlan).covers_pool atom hatom
                have hrCount : r < e.slotCount := (assign e hePlan).length_eq ▸ hr
                obtain ⟨hgeE, hleE⟩ := planOffsets_bounds hoff hePlan
                have hslotLtE : e.startSig + r < (symmetrySchema v table plan caps).declarations.signatures.length := by
                  rw [hextLen]; omega
                have hslotSig : (symmetrySchema v table plan caps).declarations.signatures[e.startSig + r]? =
                    some { parent := some (signatureId e.decl), multiplicity := .lone } := by
                  dsimp only [symmetrySchema]
                  rw [List.getElem?_append_right (by simp [hbaseLen]; omega)]
                  have hmapLen : ((schemaFor v table caps).declarations.signatures.zipIdx.map fun (sig, i) =>
                      if plan.any (fun e => signatureId e.decl == i) then { sig with isAbstract := true }
                      else sig).length = k + 1 := by simp [hbaseLen]
                  rw [hmapLen, show e.startSig + r - (k + 1) = e.startSig - (k + 1) + r by omega,
                    planOffsets_flatMap_getElem? entrySignatures hoff
                      (fun _ _ => by simp [entrySignatures]) hePlan hrCount,
                    entrySignatures, List.getElem?_replicate]
                  simp [hrCount]
                have hslotPar : ((symmetrySchema v table plan caps).declarations.signatures[e.startSig + r]).parent =
                    some id := by
                  have h := hslotSig
                  rw [List.getElem?_eq_getElem hslotLtE] at h
                  have heq := Option.some.inj h
                  rw [heq, hidEq]
                refine List.any_eq_true.mpr ⟨e.startSig + r, ?_, ?_⟩
                · refine List.mem_map.mpr
                    ⟨((symmetrySchema v table plan caps).declarations.signatures[e.startSig + r], e.startSig + r),
                    List.mem_filter.mpr ⟨List.mem_of_getElem? (i := e.startSig + r) (by simp [hslotLtE]),
                      by simp [hslotPar]⟩, rfl⟩
                · rw [attachSymmetrySlots_slot_getElem? v table b source assign t hePlan hrCount]
                  exact List.contains_iff_mem.mpr hmemSlot
          · -- `disjoint`
            intro otherPair hother
            obtain ⟨other, j⟩ := otherPair
            have hzO := List.mem_zipIdx hother
            simp only [Nat.zero_add, Nat.sub_zero] at hzO
            by_cases hjBase : j < k + 1
            · have hjBase' : j < (schemaFor v table caps).declarations.signatures.length := by omega
              let bOther := (schemaFor v table caps).declarations.signatures[j]
              have hbOtherMem : (bOther, j) ∈ (schemaFor v table caps).declarations.signatures.zipIdx :=
                List.mem_of_getElem? (i := j) (by simp [hjBase', bOther])
              have hparOther : other.parent = bOther.parent := by
                have h := hext.base_sig_parent j hjBase'
                rw [List.getElem?_eq_getElem hzO.2.1, ← hzO.2.2, List.getElem?_eq_getElem hjBase'] at h
                simpa [bOther] using h
              have hdisj := hDisjB (bOther, j) hbOtherMem
              rw [hparEq, hparOther, hsigBase t j hjBase]
              exact hdisj
            · -- `j ≥ k + 1`: extra sig has `other.parent = some (1 + e'.decl.val) ≠ decl.parent ∈ {none, some 0}`
              have hotherGet : (symmetrySchema v table plan caps).declarations.signatures[j]? = some other := by
                rw [List.getElem?_eq_getElem hzO.2.1]; exact congrArg some hzO.2.2.symm
              dsimp only [symmetrySchema] at hotherGet
              rw [List.getElem?_append_right (by simp [hbaseLen]; omega)] at hotherGet
              obtain ⟨e', _, hs'⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hotherGet)
              rw [entrySignatures, List.mem_replicate] at hs'
              rcases hs' with ⟨_, rfl⟩
              have hnePar : decl.parent ≠ some (signatureId e'.decl) := by
                rw [hparEq]
                rcases hbaseKind with ⟨_, hpn, _⟩ | ⟨_, _, hps, _⟩
                · rw [hpn]; simp
                · rw [hps]; simp [signatureId]
                  omega
              have hneB : (decl.parent != some (signatureId e'.decl)) = true := bne_iff_ne.mpr hnePar
              simp [hneB]
          · -- `multiplicity`
            rw [hmultEq]; exact hMultB
        · -- Extra slot signature `id ≥ k + 1`
          have hidxLt : id - (k + 1) < totalSlotCount plan := by rw [hextLen] at hidLt; omega
          obtain ⟨e, r, hePlan, hrCount, hpos, hgetExtra, hgetSig⟩ :=
            planOffsets_lookup (slotsFor plan assign) hoff hlenS hidxLt
          have hidEq : id = e.startSig + r := by omega
          have hdeclEq : decl = { parent := some (signatureId e.decl), multiplicity := .lone } := by
            dsimp only [symmetrySchema] at hdeclGet
            rw [List.getElem?_append_right (by simp [hbaseLen]; omega)] at hdeclGet
            have hmapLen : ((schemaFor v table caps).declarations.signatures.zipIdx.map fun (sig, i) =>
                if plan.any (fun e => signatureId e.decl == i) then { sig with isAbstract := true }
                else sig).length = k + 1 := by simp [hbaseLen]
            rw [hmapLen, hgetSig] at hdeclGet
            exact Option.some.inj hdeclGet.symm
          have hslotAtoms : ((attachSymmetrySlots (encode source) extra).unfold.state t).signatures[id]?.getD [] =
              (assign e hePlan).slots[r]?.getD [] := by
            rw [hidEq]
            exact attachSymmetrySlots_slot_getElem? v table b source assign t hePlan hrCount
          rw [hdeclEq, hslotAtoms]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · -- `included` in `signatureId e.decl`
            rw [Option.all_eq_true]
            intro p hp
            cases hp
            have hsigLt : signatureId e.decl < k + 1 := by simp [signatureId]; omega
            rw [hsigBase t (signatureId e.decl) hsigLt, encode_unfold, encode_direct, List.all_eq_true]
            intro atom hatom
            apply List.contains_iff_mem.mpr
            have hrSlot : r < (assign e hePlan).slots.length := by rw [(assign e hePlan).length_eq]; exact hrCount
            have hmemS : (assign e hePlan).slots[r] ∈ (assign e hePlan).slots := List.getElem_mem hrSlot
            have hatom' : atom ∈ (assign e hePlan).slots[r] := by
              simpa [List.getElem?_eq_getElem hrSlot] using hatom
            exact (assign e hePlan).subset_pool _ hmemS atom hatom'
          · -- `covered`: `isAbstract = false`
            simp
          · -- `disjoint` from sibling slots
            intro otherPair hother
            obtain ⟨other, j⟩ := otherPair
            have hzO := List.mem_zipIdx hother
            simp only [Nat.zero_add, Nat.sub_zero] at hzO
            by_cases hjEq : id = j
            · subst hjEq; simp
            · by_cases hjBase : j < k + 1
              · have hjBase' : j < (schemaFor v table caps).declarations.signatures.length := by omega
                have hparO : other.parent = ((schemaFor v table caps).declarations.signatures[j]).parent := by
                  have h := hext.base_sig_parent j hjBase'
                  rw [List.getElem?_eq_getElem hzO.2.1, ← hzO.2.2, List.getElem?_eq_getElem hjBase'] at h
                  simpa using h
                have hnePar : some (signatureId e.decl) ≠ other.parent := by
                  rw [hparO]
                  rcases base_sig_parent_lt (List.getElem?_eq_getElem hjBase') with
                    ⟨_, hpn, _⟩ | ⟨_, _, hps, _⟩
                  · rw [hpn]; simp
                  · rw [hps]; simp [signatureId]
                simp [bne_iff_ne.mpr hnePar]
              · have hjIdxLt : j - (k + 1) < totalSlotCount plan := by
                  have := hzO.2.1; rw [hextLen] at this; omega
                obtain ⟨e', r', he'Plan, hr'Count, hpos', _, hgetSig'⟩ :=
                  planOffsets_lookup (slotsFor plan assign) hoff hlenS hjIdxLt
                have hjEq' : j = e'.startSig + r' := by omega
                have hotherEq : other = { parent := some (signatureId e'.decl), multiplicity := .lone } := by
                  have hgetO : (symmetrySchema v table plan caps).declarations.signatures[j]? = some other := by
                    rw [List.getElem?_eq_getElem hzO.2.1]; exact congrArg some hzO.2.2.symm
                  dsimp only [symmetrySchema] at hgetO
                  rw [List.getElem?_append_right (by simp [hbaseLen]; omega)] at hgetO
                  have hmapLen : ((schemaFor v table caps).declarations.signatures.zipIdx.map fun (sig, i) =>
                      if plan.any (fun e => signatureId e.decl == i) then { sig with isAbstract := true }
                      else sig).length = k + 1 := by simp [hbaseLen]
                  rw [hmapLen, hgetSig'] at hgetO
                  exact Option.some.inj hgetO.symm
                rw [hotherEq]
                by_cases hdeq : e.decl = e'.decl
                · have heeq : e = e' := symmetryPlan_entry_unique v table b hePlan he'Plan hdeq
                  subst heeq
                  have hrNe : r ≠ r' := fun h => hjEq (by omega)
                  simp only [Bool.or_eq_true]
                  right
                  rw [hjEq', attachSymmetrySlots_slot_getElem? v table b source assign t hePlan hr'Count,
                    List.all_eq_true]
                  intro atom hatom
                  have hnot := (assign e hePlan).disjoint_slots r r'
                    (by rw [(assign e hePlan).length_eq]; exact hrCount)
                    (by rw [(assign e hePlan).length_eq]; exact hr'Count) hrNe atom hatom
                  simp [hnot]
                · have hnePar : some (signatureId e.decl) ≠ some (signatureId e'.decl) := by
                    intro h; apply hdeq; apply Fin.ext
                    have := Option.some.inj h; simp [signatureId] at this; exact this
                  simp [bne_iff_ne.mpr hnePar]
          · -- `multiplicity = .lone`
            have hrSlot : r < (assign e hePlan).slots.length := by rw [(assign e hePlan).length_eq]; exact hrCount
            have hle := (assign e hePlan).card_le_one _ (List.getElem_mem hrSlot)
            simpa [Backend.Alloy.Multiplicity.holds, List.getElem?_eq_getElem hrSlot] using hle
      · -- Fields unchanged
        intro pair hpair
        obtain ⟨fld, id⟩ := pair
        have hfldBase : (fld, id) ∈ (schemaFor v table caps).declarations.fields.zipIdx := by
          simpa [symmetrySchema] using hpair
        have hrow := hfldBaseDecl (fld, id) hfldBase
        have hfldIn : fld ∈ (schemaFor v table caps).declarations.fields := by
          have hm := List.mem_zipIdx hfldBase
          simp only [Nat.zero_add, Nat.sub_zero] at hm
          exact hm.2.2 ▸ List.getElem_mem hm.2.1
        have hownerLt : fld.owner < k + 1 := by
          simp only [schemaFor, schema, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_finRange, true_and] at hfldIn
          rcases hfldIn with (rfl | rfl) | ⟨_, rfl⟩ <;> simp
        have htgtLt : fld.target < k + 1 := by
          simp only [schemaFor, schema, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_finRange, true_and] at hfldIn
          rcases hfldIn with (rfl | rfl) | ⟨_, rfl⟩ <;> simp
        rw [hsigBase t fld.owner hownerLt, hsigBase t fld.target htgtLt]
        simpa [hstAt t] using hrow
    · -- `inventory_contains`
      intro xs hxs x hx
      rw [hstAt t] at hxs
      rcases List.mem_append.mp hxs with hbase | hex
      · exact hinvBase xs hbase x hx
      · obtain ⟨e, he, hs⟩ := List.mem_flatMap.mp hex
        rw [slotsFor_mem assign he] at hs
        have hpool := (assign e he).subset_pool xs hs x hx
        have hmemSig : x ∈ ((encode source).unfold.state t).signatures[signatureId e.decl]?.getD [] := by
          simpa [encode_unfold, encode_direct] using hpool
        have hltSig : signatureId e.decl < ((encode source).unfold.state t).signatures.length := by
          rw [hbaseStLen t]; simp [signatureId]; omega
        have hxsIn : ((encode source).unfold.state t).signatures[signatureId e.decl] ∈
            ((encode source).unfold.state t).signatures := List.getElem_mem hltSig
        have hmemSig' : x ∈ ((encode source).unfold.state t).signatures[signatureId e.decl] := by
          rw [List.getElem?_eq_getElem hltSig, Option.getD_some] at hmemSig
          exact hmemSig
        exact hinvBase _ hxsIn x hmemSig'
  refine ⟨hBaseDecl.1, hbaseSigsDecl, ?_, ?_, ?_⟩
  · -- Immutable signatures (all signatures are constant across `t`)
    intro i _ t x
    rw [hsigConst t 0]
  · -- Immutable fields
    intro i hi t row
    have hiBase : (schemaFor v table caps).mutableFields[i]? = some false := by
      simpa [symmetrySchema] using hi
    have hrow := hBaseDecl.2.2.2.1 i hiBase t row
    simpa [hstAt t, hstAt 0] using hrow
  · -- Cross-time sibling disjointness: all signatures are constant across `t`, reduce to `t = 0`!
    intro i j a b ha hb hne hpar t u x hx
    rw [hsigConst t 0] at hx
    rw [hsigConst u 0]
    have hdecl0 := (hbaseSigsDecl 0).2.1
    simp only [Backend.Alloy.Instance.declarations, Bool.and_eq_true, List.all_eq_true] at hdecl0
    have hiLt : i < (symmetrySchema v table plan caps).declarations.signatures.length :=
      (List.getElem?_eq_some_iff.mp ha).1
    have hjLt : j < (symmetrySchema v table plan caps).declarations.signatures.length :=
      (List.getElem?_eq_some_iff.mp hb).1
    have haEq : (symmetrySchema v table plan caps).declarations.signatures[i] = a := by
      simpa [hiLt] using ha
    have hbEq : (symmetrySchema v table plan caps).declarations.signatures[j] = b := by
      simpa [hjLt] using hb
    have hrow := hdecl0.1 (a, i) (List.mem_of_getElem? (i := i) (by simp [hiLt, haEq]))
    rw [sigDecl_row_iff] at hrow
    have hdisj := hrow.1.2 (b, j) (List.mem_of_getElem? (i := j) (by simp [hjLt, hbEq]))
    have hneB : (i == j) = false := beq_false_of_ne hne
    have hparB : (a.parent != b.parent) = false := by simp [hpar]
    simp only [hneB, hparB, Bool.false_or, List.all_eq_true, Bool.not_eq_true'] at hdisj
    have hnot := hdisj x hx
    intro hmem
    have hcont : (((attachSymmetrySlots (encode source) extra).unfold.state 0).signatures[j]?.getD []).contains x = true :=
      List.contains_iff_mem.mpr hmem
    rw [hcont] at hnot
    cases hnot

theorem attachSymmetrySlots_inScope (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (source : ObservedLasso k o steps)
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source e)
    (hBaseScope : (encode source).unfold.InScope (scopes v b)) :
    let plan := symmetryPlan v table b
    let extra := plan.flatMap (slotsFor plan assign)
    (attachSymmetrySlots (encode source) extra).unfold.InScope (symmetryScopes v b plan) := by
  intro plan extra
  have hoff : PlanOffsets (k + 1) plan :=
    buildSymmetryPlan_planOffsets v (staticChainTable v table) b (k + 1) (List.finRange k)
  have hlenS : ∀ e' ∈ plan, (slotsFor plan assign e').length = e'.slotCount :=
    fun _ he' => slotsFor_length assign he'
  have hscLen : (scopes v b).length = k + 1 := by simp [scopes]
  have hag := attachSymmetrySlots_baseAgrees source extra
  intro i sc hsc
  by_cases hi : i < k + 1
  · have hscBase : (scopes v b)[i]? = some sc := by
      simpa only [symmetryScopes, List.getElem?_append_left (by omega : i < (scopes v b).length)] using hsc
    obtain ⟨used, hnd, hmem, hsize⟩ := hBaseScope i sc hscBase
    refine ⟨used, hnd, fun x => ?_, hsize⟩
    rw [hmem x]
    exact exists_congr fun t => by rw [← (hag t).1 i hi]
  · have hidxLt : i - (k + 1) < totalSlotCount plan := by
      have hlen := (List.getElem?_eq_some_iff.mp hsc).1
      simp only [symmetryScopes, List.length_append, hscLen, List.length_replicate] at hlen
      omega
    have hscEq : sc = ⟨1, false⟩ := by
      simp only [symmetryScopes, List.getElem?_append_right (by omega : (scopes v b).length ≤ i),
        hscLen, List.getElem?_replicate, hidxLt, ↓reduceIte, Option.some.injEq] at hsc
      exact hsc.symm
    subst sc
    obtain ⟨e, r, hePlan, hrCount, hpos, _, _⟩ := planOffsets_lookup (slotsFor plan assign) hoff hlenS hidxLt
    have hiEq : i = e.startSig + r := by omega
    let s := (assign e hePlan).slots[r]?.getD []
    have hrSlot : r < (assign e hePlan).slots.length := by rw [(assign e hePlan).length_eq]; exact hrCount
    have hle : s.length ≤ 1 := by
      have h := (assign e hePlan).card_le_one _ (List.getElem_mem hrSlot)
      simpa [s, List.getElem?_eq_getElem hrSlot] using h
    have hnd : s.Pairwise (· ≠ ·) := by
      cases hs : s with
      | nil => exact List.Pairwise.nil
      | cons a tl =>
        cases tl with
        | nil => exact List.pairwise_singleton _ _
        | cons _ _ => rw [hs] at hle; simp at hle
    refine ⟨s, hnd, fun x => ?_, by simpa using hle⟩
    constructor
    · intro hx
      exact ⟨0, by rw [hiEq, attachSymmetrySlots_slot_getElem? v table b source assign 0 hePlan hrCount]; exact hx⟩
    · rintro ⟨t, ht⟩
      rwa [hiEq, attachSymmetrySlots_slot_getElem? v table b source assign t hePlan hrCount] at ht

theorem attachSymmetrySlots_scalarFields (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (source : ObservedLasso k o steps) (w : Nat) (t : Nat)
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source e)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (hBaseScalar : ((encode source).unfold.state t).scalarFields w (schemaFor v table caps).declarations = true) :
    let plan := symmetryPlan v table b
    let extra := plan.flatMap (slotsFor plan assign)
    ((attachSymmetrySlots (encode source) extra).unfold.state t).scalarFields w
      (symmetrySchema v table plan caps).declarations = true := by
  intro plan extra
  have hext := extendedSchema_symmetrySchema v table plan caps
  have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hag := attachSymmetrySlots_baseAgrees source extra
  simp only [Backend.Alloy.Instance.scalarFields, List.all_eq_true] at hBaseScalar ⊢
  intro pair hpair
  obtain ⟨decl, owner⟩ := pair
  have hz := List.mem_zipIdx hpair
  simp only [Nat.zero_add, Nat.sub_zero] at hz
  have hget : (symmetrySchema v table plan caps).declarations.signatures[owner]? = some decl := by
    rw [List.getElem?_eq_getElem hz.2.1]; exact congrArg some hz.2.2.symm
  by_cases hlt : owner < k + 1
  · have hlt' : owner < (schemaFor v table caps).declarations.signatures.length := by omega
    let bDecl := (schemaFor v table caps).declarations.signatures[owner]
    have hscEq : decl.scalar = bDecl.scalar := by
      have h := hext.base_sig_scalar owner hlt'
      rw [hget, List.getElem?_eq_getElem hlt'] at h
      simpa [bDecl] using h
    have hrow := hBaseScalar (bDecl, owner) (List.mem_of_getElem? (i := owner) (by simp [hlt', bDecl]))
    have hsEq := (hag t).1 owner hlt
    have hvEq := (hag t).2.2
    dsimp only at hrow ⊢
    rw [hscEq, hsEq, hvEq]
    exact hrow
  · have hge : (schemaFor v table caps).declarations.signatures.length ≤ owner := by rw [hbaseLen]; omega
    have hscFalse : decl.scalar = false := (hext.extra_sig owner decl hge hget).2
    dsimp only
    rw [hscFalse]
    rfl

/-! ## Helper lemmas for `symmetryFacts` definedness and relation evaluation -/

theorem binaryUnion_term (rs : List Rel) (h : ∀ r ∈ rs, r.Term) : (binaryUnion rs).Term := by
  cases rs with
  | nil => exact .empty .binary
  | cons r rs =>
    exact union_term rs (fun x hx => h x (List.mem_cons_of_mem _ hx)) r (h r List.mem_cons_self)

private theorem parentOrderLtPairsAcc_fst (ps : List (Fin k)) :
    (parentOrderLtPairsAcc ps).1 = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (p :: ·) ih

private theorem parentOrderLePairsAcc_fst (ps : List (Fin k)) :
    (parentOrderLePairsAcc ps).1 = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (p :: ·) ih

private theorem parentOrderLtPairs_cons (p : Fin k) (ps : List (Fin k)) :
    parentOrderLtPairs (p :: ps) =
      ps.map (fun q => Rel.product (directPool p) (directPool q)) ++ parentOrderLtPairs ps := by
  change (parentOrderLtPairsAcc ps).1.map (fun q => Rel.product (directPool p) (directPool q)) ++
    (parentOrderLtPairsAcc ps).2 = _
  rw [parentOrderLtPairsAcc_fst]
  rfl

private theorem parentOrderLePairs_cons (p : Fin k) (ps : List (Fin k)) :
    parentOrderLePairs (p :: ps) =
      (p :: ps).map (fun q => Rel.product (directPool p) (directPool q)) ++ parentOrderLePairs ps := by
  change (p :: (parentOrderLePairsAcc ps).1).map (fun q => Rel.product (directPool p) (directPool q)) ++
    (parentOrderLePairsAcc ps).2 = _
  rw [parentOrderLePairsAcc_fst]
  rfl

theorem parentOrderLtPairs_term (ps : List (Fin k)) :
    ∀ r ∈ parentOrderLtPairs ps, r.Term := by
  induction ps with
  | nil => intro _ h; cases h
  | cons p ps ih =>
    intro r hr
    rw [parentOrderLtPairs_cons] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1
      exact .product (.sig _) (.sig _)
    · exact ih r h2

theorem parentOrderLePairs_term (ps : List (Fin k)) :
    ∀ r ∈ parentOrderLePairs ps, r.Term := by
  induction ps with
  | nil => intro _ h; cases h
  | cons p ps ih =>
    intro r hr
    rw [parentOrderLePairs_cons] at hr
    rcases List.mem_append.mp hr with h1 | h2
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp h1
      exact .product (.sig _) (.sig _)
    · exact ih r h2

theorem binaryUnion_mem_eval {s : Schema} {w : Nat} {τ : Trace} {e : Environment} {t : Nat}
    (rs : List Rel) (hterm : ∀ r ∈ rs, r.Term) (row : List Atom) :
    row ∈ (binaryUnion rs).eval s w τ e t ↔ ∃ r ∈ rs, row ∈ r.eval s w τ e t := by
  cases rs with
  | nil =>
    change row ∈ [] ↔ _
    simp
  | cons r rs =>
    unfold binaryUnion
    rw [union_rows rs (fun x hx => hterm x (List.mem_cons_of_mem _ hx)) r (hterm r List.mem_cons_self)]
    simp

theorem parentOrderLt_mem_of_lt {s : Schema} {w : Nat} {τ : Trace} {e : Environment} {t : Nat}
    {ps : List (Fin k)} {i j : Nat} {p q : Fin k}
    (hi : ps[i]? = some p) (hj : ps[j]? = some q) (hlt : i < j)
    {a b : Atom}
    (ha : [a] ∈ (directPool p).eval s w τ e t)
    (hb : [b] ∈ (directPool q).eval s w τ e t) :
    [a, b] ∈ (parentOrderLt ps).eval s w τ e t := by
  unfold parentOrderLt
  rw [binaryUnion_mem_eval _ (parentOrderLtPairs_term ps)]
  have hmem : Rel.product (directPool p) (directPool q) ∈ parentOrderLtPairs ps := by
    induction ps generalizing i j with
    | nil => simp at hi
    | cons x xs ih =>
      rw [parentOrderLtPairs_cons]
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          simp only [List.getElem?_cons_succ] at hj
          refine List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_of_getElem? hj, rfl⟩)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hi hj
          exact List.mem_append_right _ (ih hi hj (by omega))
  refine ⟨Rel.product (directPool p) (directPool q), hmem, ?_⟩
  rw [Rel.eval_product (show (directPool p).Term from .sig _) (show (directPool q).Term from .sig _)]
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨[a], ha, List.mem_map.mpr ⟨[b], hb, rfl⟩⟩)

theorem parentOrderLe_mem_of_le {s : Schema} {w : Nat} {τ : Trace} {e : Environment} {t : Nat}
    {ps : List (Fin k)} {i j : Nat} {p q : Fin k}
    (hi : ps[i]? = some p) (hj : ps[j]? = some q) (hle : i ≤ j)
    {a b : Atom}
    (ha : [a] ∈ (directPool p).eval s w τ e t)
    (hb : [b] ∈ (directPool q).eval s w τ e t) :
    [a, b] ∈ (parentOrderLe ps).eval s w τ e t := by
  unfold parentOrderLe
  rw [binaryUnion_mem_eval _ (parentOrderLePairs_term ps)]
  have hmem : Rel.product (directPool p) (directPool q) ∈ parentOrderLePairs ps := by
    induction ps generalizing i j with
    | nil => simp at hi
    | cons x xs ih =>
      rw [parentOrderLePairs_cons]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        refine List.mem_append_left _ (List.mem_map.mpr ⟨q, List.mem_of_getElem? hj, rfl⟩)
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hi hj
          exact List.mem_append_right _ (ih hi hj (by omega))
  refine ⟨Rel.product (directPool p) (directPool q), hmem, ?_⟩
  rw [Rel.eval_product (show (directPool p).Term from .sig _) (show (directPool q).Term from .sig _)]
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨[a], ha, List.mem_map.mpr ⟨[b], hb, rfl⟩⟩)

private theorem formula_fold_all (a : FormulaAlgebra α) (fallback : α) (r : Rel)
    (p : Formula) (hp : p.Built) :
    (Formula.all r p).fold a fallback = a.all r (p.fold a fallback) := by
  obtain ⟨v, hv⟩ := hp.stack a
  simp [Formula.fold, Formula.all, List.foldl_append, hv, FormulaAlgebra.step]

private theorem prefixPackingFacts_defined (s : Schema) (w : Nat) (τ : Trace) (base n : Nat) :
    ∀ f ∈ prefixPackingFacts base n, f.Defined s w τ [] 0 := by
  intro f hf
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
  change (Formula.binary .implies _ _).fold (definedAlgebra s w τ) (fun _ _ _ => False) [] [] 0
  rw [Formula.fold_binary _ _ _ _ _ (.mult _ _) (.mult _ _)]
  exact ⟨trivial, trivial⟩

private theorem staticPartitionSlicesFacts_defined (v : Validated k) (s : Schema) (w : Nat) (τ : Trace) :
    ∀ (off : Nat) (slices : List (Fin k × Nat)) (f : Formula),
      f ∈ staticPartitionSlicesFacts v off slices → f.Defined s w τ [] 0
  | _, [], _, hf => by simp [staticPartitionSlicesFacts] at hf
  | off, (q, sliceSize) :: rest, f, hf => by
    simp only [staticPartitionSlicesFacts, List.foldr_cons, List.mem_append] at hf
    rcases hf with (hslot | hpack) | hrest
    · obtain ⟨i, _, hmem⟩ := List.mem_flatMap.mp hslot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact trivial
    · exact prefixPackingFacts_defined s w τ off sliceSize f hpack
    · exact staticPartitionSlicesFacts_defined v s w τ (off + sliceSize) rest f hrest

private theorem adjacentOrderFact_defined (v : Validated k) (tieBreak : TemporalTieBreak k)
    (prevSig currSig : Nat) (s : Schema) (w : Nat) (τ : Trace) :
    (adjacentOrderFact v tieBreak prevSig currSig).Defined s w τ [] 0 := by
  cases tieBreak with
  | none =>
    dsimp only [adjacentOrderFact, slotAlive]
    change (Formula.binary .releases _ _).fold (definedAlgebra s w τ) (fun _ _ _ => False) [] [] 0
    rw [Formula.fold_binary _ _ _ _ _ (.mult _ _) (.binary .implies (.mult _ _) (.mult _ _)),
      Formula.fold_binary _ _ _ _ _ (.mult _ _) (.mult _ _)]
    intro _ _; exact ⟨trivial, trivial, trivial⟩
  | strictParents ps =>
    dsimp only [adjacentOrderFact, slotAlive]
    change (Formula.binary .releases _ _).fold (definedAlgebra s w τ) (fun _ _ _ => False) [] [] 0
    rw [Formula.fold_binary _ _ _ _ _ (.mult _ _)
        (.binary .implies (.mult _ _) (.binary .conj (.mult _ _) (.subset _ _))),
      Formula.fold_binary _ _ _ _ _ (.mult _ _) (.binary .conj (.mult _ _) (.subset _ _)),
      Formula.fold_binary _ _ _ _ _ (.mult _ _) (.subset _ _)]
    intro _ _; exact ⟨trivial, trivial, trivial, trivial⟩
  | nonStrictParents ps =>
    dsimp only [adjacentOrderFact, slotAlive]
    change (Formula.binary .releases _ _).fold (definedAlgebra s w τ) (fun _ _ _ => False) [] [] 0
    rw [Formula.fold_binary _ _ _ _ _ (.mult _ _)
        (.binary .implies (.mult _ _) (.binary .conj (.mult _ _) (.subset _ _))),
      Formula.fold_binary _ _ _ _ _ (.mult _ _) (.binary .conj (.mult _ _) (.subset _ _)),
      Formula.fold_binary _ _ _ _ _ (.mult _ _) (.subset _ _)]
    intro _ _; exact ⟨trivial, trivial, trivial, trivial⟩

theorem symmetryFacts_defined (v : Validated k) (plan : List (SymmetryEntry k))
    (s : Schema) (w : Nat) (τ : Trace) :
    ∀ f ∈ symmetryFacts v plan, f.Defined s w τ [] 0 := by
  intro f hf
  obtain ⟨e, _, hfe⟩ := List.mem_flatMap.mp hf
  unfold entryFacts at hfe
  cases hk : e.kind with
  | staticPartition c upper slices =>
    rw [hk] at hfe
    exact staticPartitionSlicesFacts_defined v s w τ e.startSig slices f hfe
  | temporalOrder c slotCount pruneUnused tieBreak =>
    rw [hk] at hfe
    simp only [temporalOrderFacts, List.mem_append] at hfe
    rcases hfe with (hprune | hpack) | hadj
    · cases pruneUnused with
      | false => simp at hprune
      | true =>
        simp only [↓reduceIte, List.mem_singleton] at hprune
        subst f
        change (Formula.all _ _).fold (definedAlgebra s w τ) (fun _ _ _ => False) [] [] 0
        rw [formula_fold_all _ _ _ _ (.unary .eventually (.subset _ _)),
          Formula.fold_unary _ _ _ _ (.subset _ _)]
        intro _ _ _ _; exact trivial
    · exact prefixPackingFacts_defined s w τ e.startSig slotCount f hpack
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hadj
      exact adjacentOrderFact_defined v tieBreak (e.startSig + i) (e.startSig + i + 1) s w τ

/-! ## Mechanism 1: Static per-parent atom partitioning completeness -/

private theorem classifyDecl_staticPartition_props (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    {d c : Fin k} {upper : Nat} {slices : List (Fin k × Nat)}
    (hc : classifyDecl v (staticChainTable v table) b d = some (.staticPartition c upper slices)) :
    d ≠ v.core.structural.root ∧
    v.core.authoredAbstract[d] = false ∧
    integerDeclaration v d = false ∧
    (v.core.structural.get d).parent = some c ∧
    staticChain v table d = true ∧
    (v.core.structural.get d).localBounds.upper = .finite upper ∧
    slices = (concreteSubtypes v c).map (fun q => (q, (directScope v b q).size * upper)) := by
  unfold classifyDecl at hc
  split at hc
  · contradiction
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hnot
    dsimp only at hc
    split at hc
    · contradiction
    · cases hp : (v.core.structural.get d).parent with
      | none => simp [hp] at hc
      | some c' =>
        simp only [hp] at hc
        split at hc
        · contradiction
        · split at hc
          · next hm =>
            cases hc
            split at hm
            · next hcond =>
              simp only [Bool.and_eq_true] at hcond
              cases hup : (v.core.structural.get d).localBounds.upper with
              | unbounded => simp [hup] at hm
              | finite u =>
                simp only [hup] at hm
                split at hm
                · contradiction
                · split at hm
                  · cases hm
                    exact ⟨hnot.1.1, hnot.1.2, hnot.2, rfl, hcond.1.1.1.1, rfl, rfl⟩
                  · contradiction
            · contradiction
          · cases hc

private theorem staticPartition_slice_card_le (v : Validated k) (b : Bounds)
    (p : Fin k) (shape : PrimitiveShape v)
    (source' : ObservedLasso k o' steps) (fit' : Fits v p source' b)
    (valid' : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source'))
    {d c : Fin k} {upper : Nat}
    (hpar : (v.core.structural.get d).parent = some c)
    (hup : (v.core.structural.get d).localBounds.upper = .finite upper)
    (hallLive0 : ∀ x : Fin o', source'.objects.identities.directType[x] = d →
      (source'.objects.at 0).live[x] = true)
    (q : Fin k) :
    (((List.finRange o').filter fun x => source'.objects.identities.directType[x] == d).filter
      fun x => match source'.objects.identities.parent[x] with
        | some y => source'.objects.identities.directType[y] == q
        | none => false).length ≤ (directScope v b q).size * upper := by
  classical
  let S_child : Finset (Fin o') := Finset.univ.filter fun x =>
    source'.objects.identities.directType[x] = d ∧
    match source'.objects.identities.parent[x] with
    | some y => source'.objects.identities.directType[y] = q
    | none => false
  let S_par : Finset (Fin o') := Finset.univ.filter fun y =>
    source'.objects.identities.directType[y] = q
  have hcardChild :
      (((List.finRange o').filter fun x => source'.objects.identities.directType[x] == d).filter
        fun x => match source'.objects.identities.parent[x] with
          | some y => source'.objects.identities.directType[y] == q
          | none => false).length = S_child.card := by
    rw [← List.toFinset_card_of_nodup (((List.nodup_finRange o').filter _).filter _)]
    congr 1; ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq,
      S_child, Finset.mem_filter, Finset.mem_univ]
    cases source'.objects.identities.parent[x] <;> simp
  have hcardPar : S_par.card ≤ (directScope v b q).size := by
    have hids := completeIdentities_restrict v p source' valid'.identities
    have hbound := directScope_bound v source' b fit'.scopes shape fit'.structural.ordinary hids.concrete q
    have hlen : ((List.finRange o').filter fun y => source'.objects.identities.directType[y] == q).length =
        S_par.card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange o').filter _)]
      congr 1; ext y
      simp [S_par]
    omega
  rw [hcardChild]
  have hsub : S_child ⊆ S_par.biUnion (fun y => S_child.filter fun x => source'.objects.identities.parent[x] = some y) := by
    intro x hx
    simp only [S_child, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases hpx : source'.objects.identities.parent[x] with
    | none => simp [hpx] at hx
    | some y =>
      simp only [hpx] at hx
      refine Finset.mem_biUnion.mpr ⟨y, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hx.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.1, by simp [hpx, hx.2]⟩, hpx⟩
  have hfiber : ∀ y ∈ S_par,
      (S_child.filter fun x => source'.objects.identities.parent[x] = some y).card ≤ upper := by
    intro y hy
    let F := S_child.filter fun x => source'.objects.identities.parent[x] = some y
    by_cases hempty : F = ∅
    · change F.card ≤ upper; rw [hempty]; exact Nat.zero_le _
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      simp only [F, S_child, Finset.mem_filter, Finset.mem_univ, true_and] at hx₀
      have hx₀Live : (source'.objects.at 0).live[x₀] = true := hallLive0 x₀ hx₀.1.1
      have hyLive : (source'.objects.at 0).live[y] = true :=
        valid'.parent_live 0 (Sum.inl x₀) (Sum.inl y) hx₀Live
          ((complete_parent_object v p source' x₀ y).mpr hx₀.2)
      have hids := completeIdentities_restrict v p source' valid'.identities
      obtain ⟨c', hc', hanc⟩ := hids.parent_typed x₀ y hx₀.2
      change (v.core.structural.get source'.objects.identities.directType[x₀]).parent = some c' at hc'
      rw [hx₀.1.1, hpar] at hc'
      have hcc' : c = c' := Option.some.inj hc'
      subst hcc'
      have hyHead : Sum.inl y ∈ ((completeTrace v p source').raw
          (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).head c :=
        ⟨hyLive, hanc⟩
      have hmult : DPGraph.Predicates.InRange
          ((SemanticsBridge.BehavioralStructural.interpret v.core).family.multiplicity d)
          { z : Completion o' // z ∈ { z | ((completeTrace v p source').raw
            (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).contains d
              (Sum.inl y) z } } :=
        (valid'.states 0).multiplicities d c hpar (Sum.inl y) hyHead
      have hupSem : ((SemanticsBridge.BehavioralStructural.interpret v.core).family.multiplicity d).upper =
          DPGraph.Predicates.Upper.finite upper := by
        change (SemanticsBridge.Structural.bounds (v.core.structural.get d).localBounds).upper = _
        unfold SemanticsBridge.Structural.bounds
        cases hb : (v.core.structural.get d).localBounds with
        | mk lo hi =>
          simp only [hb] at hup
          simp only [hup]
      have henc := Clafer.Behavioral.CapacityBounds.inRange_encard_le_upper hmult hupSem
      have hsubSet : Sum.inl '' (F : Set (Fin o')) ⊆
          {z | ((completeTrace v p source').raw
            (SemanticsBridge.BehavioralStructural.interpret v.core).toEffectiveCore 0).contains d
              (Sum.inl y) z} := by
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ F := Finset.mem_coe.mp hx
        simp only [F, S_child, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
        refine ⟨⟨hyLive, hallLive0 x hx'.1.1, (complete_parent_object v p source' x y).mpr hx'.2⟩,
          hx'.1.1 ▸ Relation.ReflTransGen.refl, by
            change (v.core.structural.get d).parent ≠ none
            rw [hpar]; exact Option.some_ne_none _⟩
      have hcardEnat : (F.card : ENat) ≤ upper := by
        calc (F.card : ENat) = (F : Set (Fin o')).encard := by simp
          _ = (Sum.inl '' (F : Set (Fin o'))).encard :=
              (Function.Injective.encard_image Sum.inl_injective (F : Set (Fin o'))).symm
          _ ≤ _ := Set.encard_le_encard hsubSet
          _ ≤ upper := henc
      exact_mod_cast hcardEnat
  calc S_child.card
      ≤ (S_par.biUnion (fun y => S_child.filter fun x => source'.objects.identities.parent[x] = some y)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ y ∈ S_par, (S_child.filter fun x => source'.objects.identities.parent[x] = some y).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ S_par, upper := Finset.sum_le_sum hfiber
    _ = S_par.card * upper := by simp
    _ ≤ (directScope v b q).size * upper := Nat.mul_le_mul_right upper hcardPar

private def mech1SliceObjs (source' : ObservedLasso k o' steps) (d q : Fin k) : List (Fin o') :=
  ((List.finRange o').filter fun x => source'.objects.identities.directType[x] == d).filter
    fun x => match source'.objects.identities.parent[x] with
      | some y => source'.objects.identities.directType[y] == q
      | none => false

private def mech1SliceSlots (source' : ObservedLasso k o' steps) (d q : Fin k) (sliceSize : Nat) :
    List (List Nat) :=
  let objs := mech1SliceObjs source' d q
  (List.range sliceSize).map fun r =>
    match objs[r]? with
    | some x => [source'.objects.identities.ids[x]]
    | none => []

private def mech1Slots (source' : ObservedLasso k o' steps) (d : Fin k)
    (slices : List (Fin k × Nat)) : List (List Nat) :=
  slices.flatMap fun (q, sliceSize) => mech1SliceSlots source' d q sliceSize

private theorem mech1Slots_cons (source' : ObservedLasso k o' steps) (d q : Fin k)
    (sz : Nat) (ps : List (Fin k × Nat)) :
    mech1Slots source' d ((q, sz) :: ps) =
      mech1SliceSlots source' d q sz ++ mech1Slots source' d ps := rfl

private theorem mech1Slots_length (source' : ObservedLasso k o' steps) (d : Fin k)
    (slices : List (Fin k × Nat)) :
    (mech1Slots source' d slices).length = slices.foldl (fun acc p => acc + p.2) 0 := by
  induction slices with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨q, sz⟩
    rw [mech1Slots_cons, List.length_append, List.foldl_cons, Nat.zero_add,
      foldl_add_init Prod.snd ps sz, ← ih]
    simp [mech1SliceSlots]

private theorem mech1Slots_lookup (source' : ObservedLasso k o' steps) (d : Fin k) :
    ∀ (slices : List (Fin k × Nat)) (r : Nat),
      r < (mech1Slots source' d slices).length →
      ∃ (idx : Nat) (q : Fin k) (sz : Nat) (localR : Nat),
        slices[idx]? = some (q, sz) ∧ localR < sz ∧
        (mech1Slots source' d slices)[r]? = (mech1SliceSlots source' d q sz)[localR]? := by
  intro slices
  induction slices with
  | nil => intro r hr; simp [mech1Slots] at hr
  | cons p ps ih =>
    rcases p with ⟨q, sz⟩
    intro r hr
    rw [mech1Slots_cons, List.length_append] at hr
    have hlen : (mech1SliceSlots source' d q sz).length = sz := by simp [mech1SliceSlots]
    by_cases hlt : r < sz
    · refine ⟨0, q, sz, r, rfl, hlt, ?_⟩
      rw [mech1Slots_cons, List.getElem?_append_left (by omega)]
    · obtain ⟨idx, q', sz', localR, hget, hlr, hval⟩ := ih (r - sz) (by omega)
      refine ⟨idx + 1, q', sz', localR, hget, hlr, ?_⟩
      rw [mech1Slots_cons, List.getElem?_append_right (by omega), hlen]
      exact hval

private theorem mech1Slots_disjoint (source' : ObservedLasso k o' steps) (d : Fin k)
    (hunique : ∀ x y : Fin o', source'.objects.identities.ids[x] = source'.objects.identities.ids[y] → x = y) :
    ∀ (slices : List (Fin k × Nat)),
      (slices.map Prod.fst).Nodup →
      ∀ r₁ r₂, r₁ < (mech1Slots source' d slices).length → r₂ < (mech1Slots source' d slices).length →
        r₁ ≠ r₂ → ∀ a, a ∈ (mech1Slots source' d slices)[r₁]?.getD [] →
          a ∉ (mech1Slots source' d slices)[r₂]?.getD [] := by
  intro slices
  induction slices with
  | nil => intro _ r₁ _ hr₁; simp [mech1Slots] at hr₁
  | cons p ps ih =>
    rcases p with ⟨q, sz⟩
    intro hnd r₁ r₂ hr₁ hr₂ hne a ha1 ha2
    obtain ⟨hqNot, hnd'⟩ := List.nodup_cons.mp hnd
    have hlen : (mech1SliceSlots source' d q sz).length = sz := by simp [mech1SliceSlots]
    rw [mech1Slots_cons, List.length_append, hlen] at hr₁ hr₂
    rw [mech1Slots_cons] at ha1 ha2
    by_cases h1 : r₁ < sz <;> by_cases h2 : r₂ < sz
    · rw [List.getElem?_append_left (by omega)] at ha1
      rw [List.getElem?_append_left (by omega)] at ha2
      simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range h1, List.getElem?_range h2,
        Option.map_some, Option.getD_some] at ha1 ha2
      cases hx1 : (mech1SliceObjs source' d q)[r₁]? with
      | none => simp [hx1] at ha1
      | some x₁ =>
        cases hx2 : (mech1SliceObjs source' d q)[r₂]? with
        | none => simp [hx2] at ha2
        | some x₂ =>
          simp only [hx1, hx2, List.mem_singleton] at ha1 ha2
          have hxEq : x₁ = x₂ := hunique x₁ x₂ (ha1.symm.trans ha2)
          subst hxEq
          have hnod : (mech1SliceObjs source' d q).Nodup :=
            ((List.nodup_finRange o').filter _).filter _
          have hr1Lt : r₁ < (mech1SliceObjs source' d q).length := (List.getElem?_eq_some_iff.mp hx1).1
          have hr2Lt : r₂ < (mech1SliceObjs source' d q).length := (List.getElem?_eq_some_iff.mp hx2).1
          have hget1 : (mech1SliceObjs source' d q)[r₁] = x₁ := by simpa [hr1Lt] using hx1
          have hget2 : (mech1SliceObjs source' d q)[r₂] = x₁ := by simpa [hr2Lt] using hx2
          exact hne ((List.Nodup.getElem_inj_iff hnod).mp (hget1.trans hget2.symm))
    · rw [List.getElem?_append_left (by omega)] at ha1
      rw [List.getElem?_append_right (by omega), hlen] at ha2
      simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range h1,
        Option.map_some, Option.getD_some] at ha1
      cases hx1 : (mech1SliceObjs source' d q)[r₁]? with
      | none => simp [hx1] at ha1
      | some x₁ =>
        simp only [hx1, List.mem_singleton] at ha1
        obtain ⟨idx, q', sz', lr, hget, hlr, hval⟩ := mech1Slots_lookup source' d ps (r₂ - sz) (by omega)
        rw [hval] at ha2
        simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range hlr,
          Option.map_some, Option.getD_some] at ha2
        cases hx2 : (mech1SliceObjs source' d q')[lr]? with
        | none => simp [hx2] at ha2
        | some x₂ =>
          simp only [hx2, List.mem_singleton] at ha2
          have hxEq : x₁ = x₂ := hunique x₁ x₂ (ha1.symm.trans ha2)
          subst hxEq
          have hm1 := (List.mem_filter.mp (List.mem_of_getElem? hx1)).2
          have hm2 := (List.mem_filter.mp (List.mem_of_getElem? hx2)).2
          cases hp : source'.objects.identities.parent[x₁] with
          | none => simp [hp] at hm1
          | some y =>
            simp only [hp, beq_iff_eq] at hm1 hm2
            have hqq' : q = q' := hm1.symm.trans hm2
            subst hqq'
            exact hqNot (List.mem_map.mpr ⟨(q, sz'), List.mem_of_getElem? hget, rfl⟩)
    · rw [List.getElem?_append_right (by omega), hlen] at ha1
      rw [List.getElem?_append_left (by omega)] at ha2
      simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range h2,
        Option.map_some, Option.getD_some] at ha2
      cases hx2 : (mech1SliceObjs source' d q)[r₂]? with
      | none => simp [hx2] at ha2
      | some x₂ =>
        simp only [hx2, List.mem_singleton] at ha2
        obtain ⟨idx, q', sz', lr, hget, hlr, hval⟩ := mech1Slots_lookup source' d ps (r₁ - sz) (by omega)
        rw [hval] at ha1
        simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range hlr,
          Option.map_some, Option.getD_some] at ha1
        cases hx1 : (mech1SliceObjs source' d q')[lr]? with
        | none => simp [hx1] at ha1
        | some x₁ =>
          simp only [hx1, List.mem_singleton] at ha1
          have hxEq : x₁ = x₂ := hunique x₁ x₂ (ha1.symm.trans ha2)
          subst hxEq
          have hm1 := (List.mem_filter.mp (List.mem_of_getElem? hx1)).2
          have hm2 := (List.mem_filter.mp (List.mem_of_getElem? hx2)).2
          cases hp : source'.objects.identities.parent[x₁] with
          | none => simp [hp] at hm1
          | some y =>
            simp only [hp, beq_iff_eq] at hm1 hm2
            have hqq' : q' = q := hm1.symm.trans hm2
            subst hqq'
            exact hqNot (List.mem_map.mpr ⟨(q', sz'), List.mem_of_getElem? hget, rfl⟩)
    · rw [List.getElem?_append_right (by omega), hlen] at ha1
      rw [List.getElem?_append_right (by omega), hlen] at ha2
      exact ih hnd' (r₁ - sz) (r₂ - sz) (by omega) (by omega) (by omega) a ha1 ha2

private theorem mech1Slots_covers (source' : ObservedLasso k o' steps) (d : Fin k) :
    ∀ (slices : List (Fin k × Nat)) (q : Fin k) (sz : Nat) (x : Fin o'),
      (q, sz) ∈ slices →
      x ∈ mech1SliceObjs source' d q →
      (mech1SliceObjs source' d q).length ≤ sz →
      ∃ r < (mech1Slots source' d slices).length,
        source'.objects.identities.ids[x] ∈ (mech1Slots source' d slices)[r]?.getD [] := by
  intro slices
  induction slices with
  | nil => intro _ _ _ hmem; cases hmem
  | cons p ps ih =>
    rcases p with ⟨q₀, sz₀⟩
    intro q sz x hmem hx hle
    have hlen : (mech1SliceSlots source' d q₀ sz₀).length = sz₀ := by simp [mech1SliceSlots]
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hx
      have hrsz : r < sz₀ := Nat.lt_of_lt_of_le hr hle
      refine ⟨r, by rw [mech1Slots_cons, List.length_append, hlen]; omega, ?_⟩
      rw [mech1Slots_cons, List.getElem?_append_left (by omega)]
      simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range hrsz, Option.map_some,
        Option.getD_some, List.getElem?_eq_getElem hr, hget, List.mem_singleton]
    · obtain ⟨r, hr, hget⟩ := ih q sz x htail hx hle
      refine ⟨sz₀ + r, by rw [mech1Slots_cons, List.length_append, hlen]; omega, ?_⟩
      rw [mech1Slots_cons, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
      exact hget

private def mech1_entrySlots (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (p : Fin k) (shape : PrimitiveShape v)
    (source' : ObservedLasso k o' steps) (fit' : Fits v p source' b)
    (valid' : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source'))
    (hmod' : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source')
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (e : SymmetryEntry k) (he : e ∈ symmetryPlan v table b)
    {c : Fin k} {upper : Nat} {slices : List (Fin k × Nat)}
    (hkind : e.kind = .staticPartition c upper slices)
    (hever : ∀ x : Fin o', source'.objects.identities.directType[x] = e.decl →
      ∃ t : Nat, (source'.objects.at t).live[x] = true) :
    EntrySlots source' e := by
  have hcls := buildSymmetryPlan_mem_classify v (staticChainTable v table) b (k + 1) (List.finRange k) e he
  rw [hkind] at hcls
  obtain ⟨hneRoot, _, _, hpar, hchain, hup, hslices⟩ := classifyDecl_staticPartition_props v table b hcls
  have hallLive0 : ∀ x : Fin o', source'.objects.identities.directType[x] = e.decl →
      (source'.objects.at 0).live[x] = true := by
    intro x hx
    obtain ⟨t₀, ht₀⟩ := hever x hx
    exact Clafer.Behavioral.CapacityBounds.staticFinalChain_always_live
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source')
      (SemanticsBridge.Behavioral.Modifiers.declared table) valid' hmod'
      (staticChain_sound v table e.decl hchain) (Sum.inl x) (hx ▸ Relation.ReflTransGen.refl) ⟨t₀, ht₀⟩ 0
  have hndSlices : (slices.map Prod.fst).Nodup := by
    rw [hslices, List.map_map]
    simpa [Function.comp_def, concreteSubtypes] using (List.nodup_finRange k).filter _
  refine ⟨mech1Slots source' e.decl slices, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mech1Slots_length]; unfold SymmetryEntry.slotCount; rw [hkind]; rfl
  · intro s hs
    obtain ⟨⟨q, sz⟩, _, hs'⟩ := List.mem_flatMap.mp hs
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs'
    cases (mech1SliceObjs source' e.decl q)[r]? <;> simp
  · intro s hs a ha
    obtain ⟨⟨q, sz⟩, _, hs'⟩ := List.mem_flatMap.mp hs
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs'
    cases hx : (mech1SliceObjs source' e.decl q)[r]? with
    | none => simp [hx] at ha
    | some x =>
      simp only [hx, List.mem_singleton] at ha
      subst a
      exact List.mem_map.mpr ⟨x, (List.mem_filter.mp (List.mem_of_getElem? hx)).1, rfl⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hxType : source'.objects.identities.directType[x] = e.decl :=
      beq_iff_eq.mp (List.mem_filter.mp hx).2
    have hids := completeIdentities_restrict v p source' valid'.identities
    have hrt : source'.objects.identities.directType[source'.objects.identities.root] = v.core.structural.root :=
      hids.root_type
    have hxNeRoot : x ≠ source'.objects.identities.root := by
      intro h; apply hneRoot
      rw [← hxType, h, hrt]
    obtain ⟨y, hy⟩ := hids.parent_exists x hxNeRoot
    obtain ⟨c', hc', hanc⟩ := hids.parent_typed x y hy
    change (v.core.structural.get source'.objects.identities.directType[x]).parent = some c' at hc'
    rw [hxType, hpar] at hc'
    have hcc' : c = c' := Option.some.inj hc'
    subst hcc'
    let q := source'.objects.identities.directType[y]
    have hqMem : q ∈ concreteSubtypes v c := by
      unfold concreteSubtypes
      refine List.mem_filter.mpr ⟨List.mem_finRange q, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
      exact ⟨⟨hids.concrete y, fit'.structural.ordinary y⟩,
        SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hanc⟩
    have hpairMem : (q, (directScope v b q).size * upper) ∈ slices := by
      rw [hslices]
      exact List.mem_map.mpr ⟨q, hqMem, rfl⟩
    have hy' : source'.objects.identities.parent[x] = some y := hy
    have hxSlice : x ∈ mech1SliceObjs source' e.decl q := by
      refine List.mem_filter.mpr ⟨hx, ?_⟩
      change (match source'.objects.identities.parent[x] with
        | some y => source'.objects.identities.directType[y] == q | none => false) = true
      rw [hy']; simp [q]
    have hle := staticPartition_slice_card_le v b p shape source' fit' valid'
      hpar hup hallLive0 q
    exact mech1Slots_covers source' e.decl slices q ((directScope v b q).size * upper) x
      hpairMem hxSlice hle
  · exact mech1Slots_disjoint source' e.decl fit'.structural.unique slices hndSlices

/-! ## Mechanism 2: Pure-future temporal first-appearance ordering completeness -/

private theorem classifyDecl_temporalOrder_props (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    {d c : Fin k} {slotCount : Nat} {pruneUnused : Bool} {tieBreak : TemporalTieBreak k}
    (hc : classifyDecl v (staticChainTable v table) b d =
      some (.temporalOrder c slotCount pruneUnused tieBreak)) :
    d ≠ v.core.structural.root ∧
    v.core.authoredAbstract[d] = false ∧
    integerDeclaration v d = false ∧
    slotCount = (directScope v b d).size ∧
    (v.core.structural.get d).parent = some c ∧
    (∀ ps, tieBreak = .strictParents ps →
      ps = ((concreteSubtypes v c).filter fun q => 0 < (directScope v b q).size) ∧
      (∀ q ∈ ps, (directScope v b q).size ≤ 1) ∧
      (v.core.structural.get d).localBounds.upper = .finite 1) ∧
    (∀ ps, tieBreak = .nonStrictParents ps →
      ps = ((concreteSubtypes v c).filter fun q => 0 < (directScope v b q).size)) := by
  unfold classifyDecl at hc
  split at hc
  · contradiction
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, not_or, Bool.not_eq_true] at hnot
    dsimp only at hc
    split at hc
    · contradiction
    · cases hp : (v.core.structural.get d).parent with
      | none => simp [hp] at hc
      | some c' =>
        simp only [hp] at hc
        split at hc
        · contradiction
        · split at hc
          · next hm =>
            cases hc
            split at hm
            · cases hup' : (v.core.structural.get d).localBounds.upper with
              | unbounded => simp [hup'] at hm
              | finite u =>
                simp only [hup'] at hm
                split at hm
                · contradiction
                · split at hm
                  · cases hm
                  · contradiction
            · contradiction
          · cases hc
            refine ⟨hnot.1.1, hnot.1.2, hnot.2, rfl, rfl, ?_, ?_⟩
            · intro ps htb
              split at htb
              · next hcond =>
                simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond
                cases hup : (v.core.structural.get d).localBounds.upper with
                | unbounded => simp [hup] at htb
                | finite u =>
                  cases u with
                  | zero => simp [hup] at htb
                  | succ u' =>
                    cases u' with
                    | zero =>
                      simp only [hup, TemporalTieBreak.strictParents.injEq] at htb
                      subst ps
                      exact ⟨rfl, fun q hq => hcond.2 q hq, rfl⟩
                    | succ _ => simp [hup] at htb
              · cases htb
            · intro ps htb
              split at htb
              · cases hup : (v.core.structural.get d).localBounds.upper with
                | unbounded =>
                  simp only [hup, TemporalTieBreak.nonStrictParents.injEq] at htb
                  exact htb.symm
                | finite u =>
                  cases u with
                  | zero =>
                    simp only [hup, TemporalTieBreak.nonStrictParents.injEq] at htb
                    exact htb.symm
                  | succ u' =>
                    cases u' with
                    | zero => simp [hup] at htb
                    | succ _ =>
                      simp only [hup, TemporalTieBreak.nonStrictParents.injEq] at htb
                      exact htb.symm
              · cases htb

private def mech2Objs (source' : ObservedLasso k o' steps) (d : Fin k) : List (Fin o') :=
  (List.finRange o').filter fun x => source'.objects.identities.directType[x] == d

private def mech2ObjEmb (source' : ObservedLasso k o' steps) (d : Fin k) :
    Fin (mech2Objs source' d).length ↪ Fin o' where
  toFun := fun i => (mech2Objs source' d)[i]
  inj' := fun i j h => by
    have hnd : (mech2Objs source' d).Nodup := (List.nodup_finRange o').filter _
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)

private def mech2ParentIdx (source' : ObservedLasso k o' steps) (ps : List (Fin k))
    (x : Fin o') : Nat :=
  match source'.objects.identities.parent[x] with
  | some y => ps.idxOf source'.objects.identities.directType[y]
  | none => ps.length

private def mech2SlotsFromPerm (source' : ObservedLasso k o' steps) (d : Fin k) (slotCount : Nat)
    (π : Equiv.Perm (Fin (mech2Objs source' d).length)) : List (List Nat) :=
  (List.range slotCount).map fun r =>
    if hr : r < (mech2Objs source' d).length then
      [source'.objects.identities.ids[(mech2Objs source' d)[π ⟨r, hr⟩]]]
    else []

private def mech2_entrySlots (source' : ObservedLasso k o' steps) (e : SymmetryEntry k)
    (slotCount : Nat) (hkind : e.slotCount = slotCount)
    (hbound : (mech2Objs source' e.decl).length ≤ slotCount)
    (hunique : ∀ x y : Fin o', source'.objects.identities.ids[x] = source'.objects.identities.ids[y] → x = y)
    (π : Equiv.Perm (Fin (mech2Objs source' e.decl).length)) :
    EntrySlots source' e where
  slots := mech2SlotsFromPerm source' e.decl slotCount π
  length_eq := by simp [mech2SlotsFromPerm, hkind]
  card_le_one := by
    intro s hs
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
    split <;> simp
  subset_pool := by
    intro s hs a ha
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
    split at ha
    · simp only [List.mem_singleton] at ha
      subst a
      exact List.mem_map.mpr ⟨(mech2Objs source' e.decl)[π ⟨r, _⟩], List.getElem_mem _, rfl⟩
    · cases ha
  covers_pool := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
    let rFin := π.symm ⟨j, hj⟩
    have hrSlot : rFin.val < slotCount := Nat.lt_of_lt_of_le rFin.isLt hbound
    refine ⟨rFin.val, by simp [mech2SlotsFromPerm, hrSlot], ?_⟩
    simp only [mech2SlotsFromPerm, List.getElem?_map, List.getElem?_range hrSlot,
      Option.map_some, Option.getD_some, rFin.isLt, ↓reduceDIte]
    have hπ : π ⟨rFin.val, rFin.isLt⟩ = ⟨j, hj⟩ := π.apply_symm_apply ⟨j, hj⟩
    have hidxEq : (mech2Objs source' e.decl)[π ⟨rFin.val, rFin.isLt⟩] = x := by
      have h1 : (π ⟨rFin.val, rFin.isLt⟩).val = j := congrArg Fin.val hπ
      change (mech2Objs source' e.decl)[(π ⟨rFin.val, rFin.isLt⟩).val] = x
      simp only [h1]
      exact hget
    exact List.mem_singleton.mpr (congrArg (fun z => source'.objects.identities.ids[z]) hidxEq.symm)
  disjoint_slots := by
    intro r₁ r₂ hr₁ hr₂ hne a ha1 ha2
    simp only [mech2SlotsFromPerm, List.length_map, List.length_range] at hr₁ hr₂
    simp only [mech2SlotsFromPerm, List.getElem?_map, List.getElem?_range hr₁,
      List.getElem?_range hr₂, Option.map_some, Option.getD_some] at ha1 ha2
    split at ha1
    · next h1 =>
      split at ha2
      · next h2 =>
        simp only [List.mem_singleton] at ha1 ha2
        have hxEq := hunique _ _ (ha1.symm.trans ha2)
        have hnd : (mech2Objs source' e.decl).Nodup := (List.nodup_finRange o').filter _
        have hidx : (π ⟨r₁, h1⟩).val = (π ⟨r₂, h2⟩).val :=
          (List.Nodup.getElem_inj_iff hnd).mp hxEq
        have hfin : (⟨r₁, h1⟩ : Fin _) = ⟨r₂, h2⟩ := π.injective (Fin.ext hidx)
        exact hne (congrArg Fin.val hfin)
      · cases ha2
    · cases ha1

private def Mech2OrderedProp (source' : ObservedLasso k o' steps) (d : Fin k)
    (tieBreak : TemporalTieBreak k)
    (π : Equiv.Perm (Fin (mech2Objs source' d).length)) : Prop :=
  let m := (mech2Objs source' d).length
  let alive : Fin m → Nat → Prop :=
    fun i t => (source'.objects.at t).live[(mech2Objs source' d)[i]] = true
  match tieBreak with
  | .none =>
    ∀ (i : Nat) (hi : i + 1 < m),
      Clafer.Behavioral.SymmetryBreaking.FirstAppearRel
        (alive (π ⟨i, Nat.lt_of_succ_lt hi⟩)) (alive (π ⟨i + 1, hi⟩))
  | .strictParents ps =>
    ∀ (i : Nat) (hi : i + 1 < m),
      Clafer.Behavioral.SymmetryBreaking.FirstAppearOrderedRel
        (alive (π ⟨i, Nat.lt_of_succ_lt hi⟩)) (alive (π ⟨i + 1, hi⟩))
        (mech2ParentIdx source' ps (mech2Objs source' d)[π ⟨i, Nat.lt_of_succ_lt hi⟩] <
         mech2ParentIdx source' ps (mech2Objs source' d)[π ⟨i + 1, hi⟩])
  | .nonStrictParents ps =>
    ∀ (i : Nat) (hi : i + 1 < m),
      Clafer.Behavioral.SymmetryBreaking.FirstAppearOrderedRel
        (alive (π ⟨i, Nat.lt_of_succ_lt hi⟩)) (alive (π ⟨i + 1, hi⟩))
        (mech2ParentIdx source' ps (mech2Objs source' d)[π ⟨i, Nat.lt_of_succ_lt hi⟩] ≤
         mech2ParentIdx source' ps (mech2Objs source' d)[π ⟨i + 1, hi⟩])

private theorem mech2_exists_perm (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (p : Fin k) (shape : PrimitiveShape v)
    (source' : ObservedLasso k o' steps) (fit' : Fits v p source' b)
    (valid' : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source'))
    (e : SymmetryEntry k) (he : e ∈ symmetryPlan v table b)
    {c : Fin k} {slotCount : Nat} {pruneUnused : Bool} {tieBreak : TemporalTieBreak k}
    (hkind : e.kind = .temporalOrder c slotCount pruneUnused tieBreak) :
    ∃ π : Equiv.Perm (Fin (mech2Objs source' e.decl).length),
      Mech2OrderedProp source' e.decl tieBreak π := by
  let m := (mech2Objs source' e.decl).length
  let alive : Fin m → Nat → Prop :=
    fun i t => (source'.objects.at t).live[(mech2Objs source' e.decl)[i]] = true
  have hcls := buildSymmetryPlan_mem_classify v (staticChainTable v table) b (k + 1) (List.finRange k) e he
  rw [hkind] at hcls
  obtain ⟨hneRoot, _, _, _, hpar, hstrict, hnonstrict⟩ := classifyDecl_temporalOrder_props v table b hcls
  cases tieBreak with
  | none =>
    exact Clafer.Behavioral.SymmetryBreaking.exists_perm_firstAppear_1p alive
  | nonStrictParents ps =>
    exact Clafer.Behavioral.SymmetryBreaking.exists_perm_firstAppearOrdered_le alive
      (fun i => mech2ParentIdx source' ps (mech2Objs source' e.decl)[i])
  | strictParents ps =>
    obtain ⟨hps, hle1, hup1⟩ := hstrict ps rfl
    have hids := completeIdentities_restrict v p source' valid'.identities
    have hrt : source'.objects.identities.directType[source'.objects.identities.root] =
        v.core.structural.root := hids.root_type
    have hcard1 : ∀ (t : Nat) (i j : Fin m), alive i t → alive j t →
        mech2ParentIdx source' ps (mech2Objs source' e.decl)[i] =
        mech2ParentIdx source' ps (mech2Objs source' e.decl)[j] → i = j := by
      intro t i j hi hj hpeq
      let xi := (mech2Objs source' e.decl)[i]
      let xj := (mech2Objs source' e.decl)[j]
      have hxiType : source'.objects.identities.directType[xi] = e.decl :=
        beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem i.isLt)).2
      have hxjType : source'.objects.identities.directType[xj] = e.decl :=
        beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem j.isLt)).2
      have hxiNeRoot : xi ≠ source'.objects.identities.root := by
        intro h
        have h1 : source'.objects.identities.directType[xi] = v.core.structural.root :=
          (congrArg (fun z => source'.objects.identities.directType[z]) h).trans hrt
        exact hneRoot (hxiType.symm.trans h1)
      have hxjNeRoot : xj ≠ source'.objects.identities.root := by
        intro h
        have h1 : source'.objects.identities.directType[xj] = v.core.structural.root :=
          (congrArg (fun z => source'.objects.identities.directType[z]) h).trans hrt
        exact hneRoot (hxjType.symm.trans h1)
      obtain ⟨yi, hyi⟩ := hids.parent_exists xi hxiNeRoot
      obtain ⟨yj, hyj⟩ := hids.parent_exists xj hxjNeRoot
      have hyi' : source'.objects.identities.parent[xi] = some yi := hyi
      have hyj' : source'.objects.identities.parent[xj] = some yj := hyj
      have hqMem : ∀ (x y : Fin o'), source'.objects.identities.directType[x] = e.decl →
          source'.objects.identities.parent[x] = some y →
          source'.objects.identities.directType[y] ∈ ps := by
        intro x y hxt hpy
        obtain ⟨c', hc', hanc⟩ := hids.parent_typed x y hpy
        change (v.core.structural.get source'.objects.identities.directType[x]).parent = some c' at hc'
        rw [hxt, hpar] at hc'
        have hcc' : c = c' := Option.some.inj hc'
        subst hcc'
        rw [hps]
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
          exact ⟨⟨hids.concrete y, fit'.structural.ordinary y⟩,
            SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hanc⟩
        · have hb := directScope_bound v source' b fit'.scopes shape fit'.structural.ordinary hids.concrete
            source'.objects.identities.directType[y]
          have hpos : 0 < ((List.finRange o').filter fun z =>
              source'.objects.identities.directType[z] == source'.objects.identities.directType[y]).length :=
            List.length_pos_iff_exists_mem.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, by simp⟩⟩
          exact decide_eq_true (Nat.lt_of_lt_of_le hpos hb)
      have hqiMem : source'.objects.identities.directType[yi] ∈ ps := hqMem xi yi hxiType hyi'
      have hqjMem : source'.objects.identities.directType[yj] ∈ ps := hqMem xj yj hxjType hyj'
      change mech2ParentIdx source' ps xi = mech2ParentIdx source' ps xj at hpeq
      unfold mech2ParentIdx at hpeq
      rw [hyi', hyj'] at hpeq
      have hqEq : source'.objects.identities.directType[yi] = source'.objects.identities.directType[yj] := by
        have hlt1 : ps.idxOf source'.objects.identities.directType[yi] < ps.length :=
          List.idxOf_lt_length_iff.mpr hqiMem
        have hget1 := List.getElem_idxOf hlt1
        have hlt2 : ps.idxOf source'.objects.identities.directType[yj] < ps.length :=
          List.idxOf_lt_length_iff.mpr hqjMem
        have hget2 := List.getElem_idxOf hlt2
        rw [← hget1, ← hget2]
        congr 1
      -- Because `(directScope v b q).size ≤ 1`, `yi` and `yj` must be the exact same object!
      have hyEq : yi = yj := by
        let q := source'.objects.identities.directType[yi]
        have hbound := directScope_bound v source' b fit'.scopes shape fit'.structural.ordinary hids.concrete q
        have hqLe1 : (directScope v b q).size ≤ 1 := hle1 q hqiMem
        let ys := (List.finRange o').filter fun z => source'.objects.identities.directType[z] == q
        have hyiIn : yi ∈ ys := List.mem_filter.mpr ⟨List.mem_finRange yi, by simp [q]⟩
        have hyjIn : yj ∈ ys := List.mem_filter.mpr ⟨List.mem_finRange yj, by simp [q, hqEq]⟩
        have hlenLe1 : ys.length ≤ 1 := hbound.trans hqLe1
        cases hys : ys with
        | nil => rw [hys] at hyiIn; cases hyiIn
        | cons z zs =>
          cases zs with
          | nil =>
            rw [hys] at hyiIn hyjIn
            exact (List.mem_singleton.mp hyiIn).trans (List.mem_singleton.mp hyjIn).symm
          | cons _ _ => rw [hys] at hlenLe1; simp at hlenLe1
      have hparEq : (completeTrace v p source').identities.parent (Sum.inl xi) =
          (completeTrace v p source').identities.parent (Sum.inl xj) := by
        rw [(complete_parent_object v p source' xi yi).mpr hyi',
          (complete_parent_object v p source' xj yj).mpr hyj', hyEq]
      have hupSem1 : ((SemanticsBridge.BehavioralStructural.interpret v.core).family.multiplicity e.decl).upper =
          DPGraph.Predicates.Upper.finite 1 := by
        change (SemanticsBridge.Structural.bounds (v.core.structural.get e.decl).localBounds).upper = _
        unfold SemanticsBridge.Structural.bounds
        cases hb : (v.core.structural.get e.decl).localBounds with
        | mk lo hi =>
          simp only [hb] at hup1
          simp only [hup1]
      exact Clafer.Behavioral.SymmetryBreaking.structuralValid_cardHigh_one_distinct_parents
        valid' hpar hupSem1 (Nat.le_refl 1)
        ((mech2ObjEmb source' e.decl).trans ⟨Sum.inl, Sum.inl_injective⟩)
        (fun idx => beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem idx.isLt)).2)
        t hi hj hparEq
    exact Clafer.Behavioral.SymmetryBreaking.exists_perm_firstAppearOrdered_lt alive
      (fun i => mech2ParentIdx source' ps (mech2Objs source' e.decl)[i]) hcard1

/-! ## Satisfaction of emitted `symmetryFacts` under the canonical slot assignment -/

private theorem live_typeOf_isSome (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (depth : Nat) :
    ((live v).typeOf (schemaFor v table) depth 0).isSome = true := by
  have hsig : signatureId v.core.structural.root < (schemaFor v table).declarations.signatures.length := by
    simp only [schemaFor, schema, List.length_cons, List.length_map, List.length_finRange, signatureId]
    omega
  have hfld : 1 < (schemaFor v table).declarations.fields.length := by
    simp [schemaFor, schema]
  simp only [live, root, directPool, Rel.typeOf, Rel.fold, Rel.join, Rel.sig, Rel.field,
    List.foldl_append, List.foldl_cons, List.foldl_nil, RelAlgebra.step, hsig, hfld, ↓reduceIte]
  rfl

private theorem parent_typeOf_isSome (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (depth : Nat) :
    (parent.typeOf (schemaFor v table) depth 0).isSome = true := by
  have hfld : 0 < (schemaFor v table).declarations.fields.length := by
    simp [schemaFor, schema]
  simp only [parent, Rel.typeOf, Rel.fold, Rel.field, List.foldl_cons, List.foldl_nil,
    RelAlgebra.step, hfld, ↓reduceIte]
  rfl

private theorem slotAlive_holds_iff (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (source' : ObservedLasso k o' steps)
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source' e)
    (hunique : ∀ x y : Fin o', source'.objects.identities.ids[x] = source'.objects.identities.ids[y] → x = y)
    (hrootType : source'.objects.identities.directType[source'.objects.identities.root] = v.core.structural.root)
    (hrootOnly : ∀ x : Fin o', source'.objects.identities.directType[x] = v.core.structural.root →
      x = source'.objects.identities.root)
    (w : Nat) (t : Nat) {e : SymmetryEntry k} (he : e ∈ symmetryPlan v table b)
    {r : Nat} (hr : r < e.slotCount) :
    (slotAlive v (e.startSig + r)).Holds (symmetrySchema v table (symmetryPlan v table b)) w
      (attachSymmetrySlots (encode source')
        ((symmetryPlan v table b).flatMap (slotsFor (symmetryPlan v table b) assign))).unfold [] t ↔
      ∃ x : Fin o', source'.objects.identities.ids[x] ∈ (assign e he).slots[r]?.getD [] ∧
        (source'.objects.at t).live[x] = true := by
  let plan := symmetryPlan v table b
  let target := attachSymmetrySlots (encode source') (plan.flatMap (slotsFor plan assign))
  have hext := extendedSchema_symmetrySchema v table plan
  have hbaseLen : (schemaFor v table).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hag : TraceBaseAgrees (schemaFor v table).declarations.signatures.length
      (encode source').unfold target.unfold := by
    rw [hbaseLen]; exact attachSymmetrySlots_baseAgrees source' (plan.flatMap (slotsFor plan assign))
  have hliveEq : (live v).eval (symmetrySchema v table plan) w target.unfold [] t =
      (live v).eval (schema v) w (encode source').unfold [] t := by
    change (live v).eval (symmetrySchema v table plan) w target.unfold [] t =
      (live v).eval (schemaFor v table) w (encode source').unfold [] t
    exact rel_eval_eq_of_extended (schemaFor v table) (symmetrySchema v table plan) hext w
      (encode source').unfold target.unfold hag 0 0 (live v) (live_typeOf_isSome v table 0)
      [] t [] [] (fun _ h => by omega)
  let rep := encode_rep v source' hunique hrootType hrootOnly
  have hliveMeaning : ∀ row, row ∈ (live v).eval (symmetrySchema v table plan) w target.unfold [] t ↔
      ∃ x : Fin o', (source'.objects.at t).live[x] = true ∧ row = [Atom.object source'.objects.identities.ids[x]] := by
    intro row
    rw [hliveEq]
    simpa [rep, TraceRep.label, encode_rep, Set.mem_ofPred_eq, encodeObjects_label] using rep.live_meaning w [] t row
  have hsigEval : (Rel.sig (e.startSig + r)).eval (symmetrySchema v table plan) w target.unfold [] t =
      ((assign e he).slots[r]?.getD []).map fun a => [Atom.object a] := by
    change ((target.unfold.state t).signatures[e.startSig + r]?.getD []).map _ = _
    rw [attachSymmetrySlots_slot_getElem? v table b source' assign t he hr]
  change Backend.Alloy.Multiplicity.holds .some
    (((Rel.inter (.sig (e.startSig + r)) (live v)).eval (symmetrySchema v table plan) w target.unfold [] t).eraseDups.length) = true ↔ _
  simp only [Backend.Alloy.Multiplicity.holds, decide_eq_true_eq, List.length_pos_iff_exists_mem,
    List.mem_eraseDups]
  rw [Rel.eval_inter (.sig _) (live_term v)]
  simp only [List.mem_filter, List.contains_iff_mem, hsigEval, List.mem_map]
  constructor
  · rintro ⟨row, ⟨⟨a, ha, rfl⟩, hliveRow⟩⟩
    obtain ⟨x, hxlive, hxEq⟩ := (hliveMeaning [Atom.object a]).mp hliveRow
    have haEq : a = source'.objects.identities.ids[x] := by
      cases hxEq; rfl
    exact ⟨x, haEq ▸ ha, hxlive⟩
  · rintro ⟨x, hxSlot, hxlive⟩
    refine ⟨[Atom.object source'.objects.identities.ids[x]],
      ⟨⟨source'.objects.identities.ids[x], hxSlot, rfl⟩,
        (hliveMeaning _).mpr ⟨x, hxlive, rfl⟩⟩⟩

private theorem slot_join_parent_eval (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (source' : ObservedLasso k o' steps)
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source' e)
    (hunique : ∀ x y : Fin o', source'.objects.identities.ids[x] = source'.objects.identities.ids[y] → x = y)
    (hrootType : source'.objects.identities.directType[source'.objects.identities.root] = v.core.structural.root)
    (hrootOnly : ∀ x : Fin o', source'.objects.identities.directType[x] = v.core.structural.root →
      x = source'.objects.identities.root)
    (w : Nat) (t : Nat) {e : SymmetryEntry k} (he : e ∈ symmetryPlan v table b)
    {r : Nat} (hr : r < e.slotCount) (row : List Atom) :
    row ∈ (Rel.join (.sig (e.startSig + r)) parent).eval (symmetrySchema v table (symmetryPlan v table b)) w
      (attachSymmetrySlots (encode source')
        ((symmetryPlan v table b).flatMap (slotsFor (symmetryPlan v table b) assign))).unfold [] t ↔
      ∃ (x y : Fin o'),
        source'.objects.identities.ids[x] ∈ (assign e he).slots[r]?.getD [] ∧
        source'.objects.identities.parent[x] = some y ∧
        row = [Atom.object source'.objects.identities.ids[y]] := by
  let plan := symmetryPlan v table b
  let target := attachSymmetrySlots (encode source') (plan.flatMap (slotsFor plan assign))
  have hext := extendedSchema_symmetrySchema v table plan
  have hbaseLen : (schemaFor v table).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hag : TraceBaseAgrees (schemaFor v table).declarations.signatures.length
      (encode source').unfold target.unfold := by
    rw [hbaseLen]; exact attachSymmetrySlots_baseAgrees source' (plan.flatMap (slotsFor plan assign))
  have hparEq : parent.eval (symmetrySchema v table plan) w target.unfold [] t =
      parent.eval (schema v) w (encode source').unfold [] t := by
    change parent.eval (symmetrySchema v table plan) w target.unfold [] t =
      parent.eval (schemaFor v table) w (encode source').unfold [] t
    exact rel_eval_eq_of_extended (schemaFor v table) (symmetrySchema v table plan) hext w
      (encode source').unfold target.unfold hag 0 0 parent (parent_typeOf_isSome v table 0)
      [] t [] [] (fun _ h => by omega)
  let rep := encode_rep v source' hunique hrootType hrootOnly
  have hparMeaning : ∀ r', r' ∈ parent.eval (symmetrySchema v table plan) w target.unfold [] t ↔
      ∃ x y : Fin o', source'.objects.identities.parent[x] = some y ∧
        r' = [Atom.object source'.objects.identities.ids[x], Atom.object source'.objects.identities.ids[y]] := by
    intro r'
    rw [hparEq]
    simpa [rep, TraceRep.label, encode_rep, encodeObjects_label] using rep.parent_meaning w [] t r'
  have hsigEval : (Rel.sig (e.startSig + r)).eval (symmetrySchema v table plan) w target.unfold [] t =
      ((assign e he).slots[r]?.getD []).map fun a => [Atom.object a] := by
    change ((target.unfold.state t).signatures[e.startSig + r]?.getD []).map _ = _
    rw [attachSymmetrySlots_slot_getElem? v table b source' assign t he hr]
  change row ∈ (Rel.join (.sig (e.startSig + r)) parent).eval (symmetrySchema v table plan) w target.unfold [] t ↔ _
  rw [Rel.eval_join (.sig _) (show parent.Term from .field 0), hsigEval]
  simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, prow, ⟨hprow, hmatch⟩, rfl⟩
    obtain ⟨x, y, hpxy, rfl⟩ := (hparMeaning prow).mp hprow
    simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq, Atom.object.injEq] at hmatch
    subst a
    exact ⟨x, y, ha, hpxy, rfl⟩
  · rintro ⟨x, y, hxSlot, hpxy, rfl⟩
    refine ⟨[Atom.object source'.objects.identities.ids[x]],
      ⟨source'.objects.identities.ids[x], hxSlot, rfl⟩,
      [Atom.object source'.objects.identities.ids[x], Atom.object source'.objects.identities.ids[y]],
      ⟨(hparMeaning _).mpr ⟨x, y, hpxy, rfl⟩, rfl⟩, rfl⟩

private theorem prefixPacking_holds (s : Schema) (w : Nat) (τ : Trace) (base n : Nat)
    (hpack : ∀ i < n - 1,
      ((τ.state 0).signatures[base + i + 1]?.getD []).length > 0 →
      ((τ.state 0).signatures[base + i]?.getD []).length > 0) :
    ∀ f ∈ prefixPackingFacts base n, f.Holds s w τ [] 0 := by
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
  have hilt : i < n - 1 := List.mem_range.mp hi
  change (Formula.binary .implies _ _).fold (formulaAlgebra s w τ) (fun _ _ _ => False) [] [] 0
  rw [Formula.fold_binary _ _ _ _ _ (.mult _ _) (.mult _ _)]
  intro hnext
  change Backend.Alloy.Multiplicity.holds .some
    (((τ.state 0).signatures[base + i + 1]?.getD []).map fun a => [Atom.object a]).eraseDups.length = true at hnext
  have h1 : (((τ.state 0).signatures[base + i + 1]?.getD []).map fun a => [Atom.object a]).eraseDups.length > 0 := by
    simpa [Backend.Alloy.Multiplicity.holds] using hnext
  have hlen1 : ((τ.state 0).signatures[base + i + 1]?.getD []).length > 0 := by
    obtain ⟨row, hrow⟩ := List.length_pos_iff_exists_mem.mp h1
    obtain ⟨a, ha, _⟩ := List.mem_map.mp (List.mem_eraseDups.mp hrow)
    exact List.length_pos_iff_exists_mem.mpr ⟨a, ha⟩
  have hlen0 := hpack i hilt hlen1
  obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp hlen0
  have h0 : (((τ.state 0).signatures[base + i]?.getD []).map fun a => [Atom.object a]).eraseDups.length > 0 :=
    List.length_pos_iff_exists_mem.mpr ⟨[Atom.object a], List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩
  change Backend.Alloy.Multiplicity.holds .some
    (((τ.state 0).signatures[base + i]?.getD []).map fun a => [Atom.object a]).eraseDups.length = true
  simpa [Backend.Alloy.Multiplicity.holds] using h0

private theorem mech1_slicesFacts_holds (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (source' : ObservedLasso k o' steps)
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source' e)
    (hunique : ∀ x y : Fin o', source'.objects.identities.ids[x] = source'.objects.identities.ids[y] → x = y)
    (hrootType : source'.objects.identities.directType[source'.objects.identities.root] = v.core.structural.root)
    (hrootOnly : ∀ x : Fin o', source'.objects.identities.directType[x] = v.core.structural.root →
      x = source'.objects.identities.root)
    (w : Nat) (e : SymmetryEntry k) (he : e ∈ symmetryPlan v table b)
    (hallLive0 : ∀ x : Fin o', source'.objects.identities.directType[x] = e.decl →
      (source'.objects.at 0).live[x] = true) :
    let plan := symmetryPlan v table b
    let target := attachSymmetrySlots (encode source') (plan.flatMap (slotsFor plan assign))
    ∀ (off : Nat) (rem : List (Fin k × Nat)),
      (∀ (i : Nat), i < (mech1Slots source' e.decl rem).length →
        off + i < e.startSig + e.slotCount ∧
        e.startSig ≤ off + i ∧
        ((assign e he).slots[off + i - e.startSig]?.getD []) =
          (mech1Slots source' e.decl rem)[i]?.getD []) →
      ∀ f ∈ staticPartitionSlicesFacts v off rem,
        f.Holds (symmetrySchema v table plan) w target.unfold [] 0 := by
  intro plan target off rem halign
  have hext := extendedSchema_symmetrySchema v table plan
  have hbaseLen : (schemaFor v table).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hag : TraceBaseAgrees (schemaFor v table).declarations.signatures.length
      (encode source').unfold target.unfold := by
    rw [hbaseLen]; exact attachSymmetrySlots_baseAgrees source' (plan.flatMap (slotsFor plan assign))
  let rep := encode_rep v source' hunique hrootType hrootOnly
  induction rem generalizing off with
  | nil => intro _ hf; simp [staticPartitionSlicesFacts] at hf
  | cons p ps ih =>
    rcases p with ⟨q, sz⟩
    have hlenQ : (mech1SliceSlots source' e.decl q sz).length = sz := by simp [mech1SliceSlots]
    have hslotAt : ∀ i < sz,
        (target.unfold.state 0).signatures[off + i]?.getD [] =
          (mech1SliceSlots source' e.decl q sz)[i]?.getD [] := by
      intro i hi
      have hltRem : i < (mech1Slots source' e.decl ((q, sz) :: ps)).length := by
        rw [mech1Slots_cons, List.length_append, hlenQ]; omega
      obtain ⟨h1, h2, h3⟩ := halign i hltRem
      have hr : off + i - e.startSig < e.slotCount := by omega
      have hpos : off + i = e.startSig + (off + i - e.startSig) := by omega
      rw [hpos, attachSymmetrySlots_slot_getElem? v table b source' assign 0 he hr, h3, mech1Slots_cons]
      rw [List.getElem?_append_left (by omega)]
    intro f hf
    simp only [staticPartitionSlicesFacts, List.foldr_cons, List.mem_append] at hf
    rcases hf with (hslot | hpack) | hrest
    · obtain ⟨i, hi, hmem⟩ := List.mem_flatMap.mp hslot
      have hiLt : i < sz := List.mem_range.mp hi
      have hltRem : i < (mech1Slots source' e.decl ((q, sz) :: ps)).length := by
        rw [mech1Slots_cons, List.length_append, hlenQ]; omega
      obtain ⟨h1, h2, h3⟩ := halign i hltRem
      have hr : off + i - e.startSig < e.slotCount := by omega
      have hpos : off + i = e.startSig + (off + i - e.startSig) := by omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · -- `(s . parent) ⊆ directPool q`
        intro row hrow
        rw [hpos] at hrow
        obtain ⟨x, y, hxSlot, hpxy, rfl⟩ :=
          (slot_join_parent_eval v table b source' assign hunique hrootType hrootOnly w 0 he hr row).mp hrow
        rw [h3, mech1Slots_cons, List.getElem?_append_left (by omega)] at hxSlot
        simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range hiLt,
          Option.map_some, Option.getD_some] at hxSlot
        cases hx0 : (mech1SliceObjs source' e.decl q)[i]? with
        | none => simp [hx0] at hxSlot
        | some x₀ =>
          simp only [hx0, List.mem_singleton] at hxSlot
          have hxEq : x = x₀ := hunique x x₀ hxSlot
          subst hxEq
          have hmf := (List.mem_filter.mp (List.mem_of_getElem? hx0)).2
          simp only [hpxy, beq_iff_eq] at hmf
          change [Atom.object source'.objects.identities.ids[y]] ∈
            ((target.unfold.state 0).signatures[signatureId q]?.getD []).map _
          have hqLt : signatureId q < k + 1 := by simp [signatureId]; omega
          rw [(hag 0).1 (signatureId q) (by rw [hbaseLen]; exact hqLt), encode_unfold, encode_direct]
          exact List.mem_map.mpr ⟨source'.objects.identities.ids[y],
            List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, by simp [hmf]⟩, rfl⟩, rfl⟩
      · -- `s ⊆ live v`
        intro row hrow
        change row ∈ ((target.unfold.state 0).signatures[off + i]?.getD []).map _ at hrow
        rw [hslotAt i hiLt] at hrow
        simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range hiLt,
          Option.map_some, Option.getD_some] at hrow
        cases hx0 : (mech1SliceObjs source' e.decl q)[i]? with
        | none => simp [hx0] at hrow
        | some x₀ =>
          simp only [hx0, List.map_cons, List.map_nil, List.mem_singleton] at hrow
          subst row
          have hxType : source'.objects.identities.directType[x₀] = e.decl :=
            beq_iff_eq.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_of_getElem? hx0)).1).2
          have hlive0 := hallLive0 x₀ hxType
          have hliveEq : (live v).eval (symmetrySchema v table plan) w target.unfold [] 0 =
              (live v).eval (schema v) w (encode source').unfold [] 0 := by
            change (live v).eval (symmetrySchema v table plan) w target.unfold [] 0 =
              (live v).eval (schemaFor v table) w (encode source').unfold [] 0
            exact rel_eval_eq_of_extended (schemaFor v table) (symmetrySchema v table plan) hext w
              (encode source').unfold target.unfold hag 0 0 (live v) (live_typeOf_isSome v table 0)
              [] 0 [] [] (fun _ h => by omega)
          rw [hliveEq]
          exact (rep.live_meaning w [] 0 _).mpr ⟨x₀, hlive0, rfl⟩
    · -- Within-slice prefix packing
      apply prefixPacking_holds _ _ _ off sz ?_ f hpack
      intro i hi hnext
      rw [show off + i + 1 = off + (i + 1) by omega, hslotAt (i + 1) (by omega)] at hnext
      rw [hslotAt i (by omega)]
      simp only [mech1SliceSlots, List.getElem?_map, List.getElem?_range (by omega : i + 1 < sz),
        List.getElem?_range (by omega : i < sz), Option.map_some, Option.getD_some] at hnext ⊢
      cases hx1 : (mech1SliceObjs source' e.decl q)[i + 1]? with
      | none => simp [hx1] at hnext
      | some _ =>
        have hlt1 : i + 1 < (mech1SliceObjs source' e.decl q).length := (List.getElem?_eq_some_iff.mp hx1).1
        rw [List.getElem?_eq_getElem (by omega : i < (mech1SliceObjs source' e.decl q).length)]
        simp
    · -- Remaining slices
      apply ih (off + sz) ?_ f hrest
      intro i hi
      have hltRem : sz + i < (mech1Slots source' e.decl ((q, sz) :: ps)).length := by
        rw [mech1Slots_cons, List.length_append, hlenQ]; omega
      obtain ⟨h1, h2, h3⟩ := halign (sz + i) hltRem
      refine ⟨by omega, by omega, ?_⟩
      rw [show off + sz + i - e.startSig = off + (sz + i) - e.startSig by omega, h3, mech1Slots_cons,
        List.getElem?_append_right (by omega), hlenQ, Nat.add_sub_cancel_left]

/-! ## Mechanism 2 emitted facts satisfaction -/

private theorem mech2_slotAlive_iff (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (source' : ObservedLasso k o' steps)
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source' e)
    (hunique : ∀ x y : Fin o', source'.objects.identities.ids[x] = source'.objects.identities.ids[y] → x = y)
    (hrootType : source'.objects.identities.directType[source'.objects.identities.root] = v.core.structural.root)
    (hrootOnly : ∀ x : Fin o', source'.objects.identities.directType[x] = v.core.structural.root →
      x = source'.objects.identities.root)
    (decl : Fin k) (startSig : Nat) (c : Fin k) (slotCount : Nat) (pruneUnused : Bool)
    (tieBreak : TemporalTieBreak k)
    (he : (⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩ : SymmetryEntry k) ∈
      symmetryPlan v table b)
    (π : Equiv.Perm (Fin (mech2Objs source' decl).length))
    (hslotsEq : (assign ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩ he).slots =
      mech2SlotsFromPerm source' decl slotCount π)
    {r : Nat} (hr : r < slotCount) (t : Nat) :
    let plan := symmetryPlan v table b
    let target := attachSymmetrySlots (encode source') (plan.flatMap (slotsFor plan assign))
    (slotAlive v (startSig + r)).Holds (symmetrySchema v table plan) b.bitwidth target.unfold [] t ↔
      ∃ hrM : r < (mech2Objs source' decl).length,
        (source'.objects.at t).live[(mech2Objs source' decl)[π ⟨r, hrM⟩]] = true := by
  intro plan target
  let e : SymmetryEntry k := ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩
  have hrE : r < e.slotCount := hr
  change (slotAlive v (e.startSig + r)).Holds _ _ _ [] t ↔ _
  rw [slotAlive_holds_iff v table b source' assign hunique hrootType hrootOnly b.bitwidth t he hrE,
    hslotsEq]
  simp only [mech2SlotsFromPerm, List.getElem?_map, List.getElem?_range hr,
    Option.map_some, Option.getD_some]
  split
  · next hrM =>
    constructor
    · rintro ⟨x, hx, hxl⟩
      have hxEq := hunique _ _ (List.mem_singleton.mp hx)
      subst hxEq; exact ⟨hrM, hxl⟩
    · rintro ⟨_, hxl⟩
      exact ⟨_, List.mem_singleton_self _, hxl⟩
  · next hnot => simp [hnot]

private theorem mech2_parentPair_eval (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (p : Fin k) (shape : PrimitiveShape v)
    (source' : ObservedLasso k o' steps) (fit' : Fits v p source' b)
    (valid' : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source'))
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source' e)
    (decl : Fin k) (startSig : Nat) (c : Fin k) (slotCount : Nat) (pruneUnused : Bool)
    (tieBreak : TemporalTieBreak k)
    (he : (⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩ : SymmetryEntry k) ∈
      symmetryPlan v table b)
    (hpar : (v.core.structural.get decl).parent = some c)
    (π : Equiv.Perm (Fin (mech2Objs source' decl).length))
    (hslotsEq : (assign ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩ he).slots =
      mech2SlotsFromPerm source' decl slotCount π)
    (ps : List (Fin k))
    (hps : ps = ((concreteSubtypes v c).filter fun q => 0 < (directScope v b q).size))
    {i : Nat} (hiLt : i < slotCount - 1) (j : Nat)
    (hi1M : i + 1 < (mech2Objs source' decl).length) (row : List Atom) :
    let plan := symmetryPlan v table b
    let target := attachSymmetrySlots (encode source') (plan.flatMap (slotsFor plan assign))
    row ∈ (Rel.product (Rel.join (.sig (startSig + i)) parent)
      (Rel.join (.sig (startSig + i + 1)) parent)).eval
        (symmetrySchema v table plan) b.bitwidth target.unfold [] j →
    ∃ (y1 y2 : Fin o'),
      row = [Atom.object source'.objects.identities.ids[y1],
             Atom.object source'.objects.identities.ids[y2]] ∧
      source'.objects.identities.parent[(mech2Objs source' decl)[π ⟨i, Nat.lt_of_succ_lt hi1M⟩]] = some y1 ∧
      source'.objects.identities.parent[(mech2Objs source' decl)[π ⟨i + 1, hi1M⟩]] = some y2 ∧
      source'.objects.identities.directType[y1] ∈ ps ∧
      source'.objects.identities.directType[y2] ∈ ps ∧
      [Atom.object source'.objects.identities.ids[y1]] ∈
        (directPool source'.objects.identities.directType[y1]).eval
          (symmetrySchema v table plan) b.bitwidth target.unfold [] j ∧
      [Atom.object source'.objects.identities.ids[y2]] ∈
        (directPool source'.objects.identities.directType[y2]).eval
          (symmetrySchema v table plan) b.bitwidth target.unfold [] j := by
  intro plan target hrow
  let e : SymmetryEntry k := ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩
  have heStart : e.startSig = startSig := rfl
  have hprevLt : i < e.slotCount := by change i < slotCount; omega
  have hcurrLt : i + 1 < e.slotCount := by change i + 1 < slotCount; omega
  have hids := completeIdentities_restrict v p source' valid'.identities
  have hbaseLen : (schemaFor v table).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hag : TraceBaseAgrees (schemaFor v table).declarations.signatures.length
      (encode source').unfold target.unfold := by
    rw [hbaseLen]; exact attachSymmetrySlots_baseAgrees source' (plan.flatMap (slotsFor plan assign))
  have hiM : i < (mech2Objs source' decl).length := Nat.lt_of_succ_lt hi1M
  rw [Rel.eval_product (show (Rel.join (.sig _) parent).Term from .join (.sig _) (.field 0))
    (show (Rel.join (.sig _) parent).Term from .join (.sig _) (.field 0))] at hrow
  obtain ⟨r1, hr1, hm⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hrow)
  obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hm
  rw [← heStart] at hr1
  obtain ⟨x1, y1, hx1Slot, hp1, rfl⟩ :=
    (slot_join_parent_eval v table b source' assign fit'.structural.unique hids.root_type
      hids.root_only b.bitwidth j he hprevLt r1).mp hr1
  rw [show startSig + i + 1 = e.startSig + (i + 1) by rw [heStart]; omega] at hr2
  obtain ⟨x2, y2, hx2Slot, hp2, rfl⟩ :=
    (slot_join_parent_eval v table b source' assign fit'.structural.unique hids.root_type
      hids.root_only b.bitwidth j he hcurrLt r2).mp hr2
  rw [hslotsEq] at hx1Slot hx2Slot
  simp only [mech2SlotsFromPerm, List.getElem?_map, List.getElem?_range (by omega : i < slotCount),
    List.getElem?_range (by omega : i + 1 < slotCount), Option.map_some, Option.getD_some,
    hiM, hi1M, ↓reduceDIte, List.mem_singleton] at hx1Slot hx2Slot
  have hx1Eq : x1 = (mech2Objs source' decl)[π ⟨i, hiM⟩] := fit'.structural.unique _ _ hx1Slot
  have hx2Eq : x2 = (mech2Objs source' decl)[π ⟨i + 1, hi1M⟩] := fit'.structural.unique _ _ hx2Slot
  have hp1m : source'.objects.identities.parent[(mech2Objs source' decl)[π ⟨i, hiM⟩]] = some y1 :=
    (congrArg (fun z => source'.objects.identities.parent[z]) hx1Eq.symm).trans hp1
  have hp2m : source'.objects.identities.parent[(mech2Objs source' decl)[π ⟨i + 1, hi1M⟩]] = some y2 :=
    (congrArg (fun z => source'.objects.identities.parent[z]) hx2Eq.symm).trans hp2
  have hmemActive : ∀ (x y : Fin o'), source'.objects.identities.directType[x] = decl →
      source'.objects.identities.parent[x] = some y →
      source'.objects.identities.directType[y] ∈ ps := by
    intro x y hxt hpy
    obtain ⟨c', hc', hanc⟩ := hids.parent_typed x y hpy
    change (v.core.structural.get source'.objects.identities.directType[x]).parent = some c' at hc'
    rw [hxt, hpar] at hc'
    have hcc' : c = c' := Option.some.inj hc'
    subst hcc'
    rw [hps]
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem]
      exact ⟨⟨hids.concrete y, fit'.structural.ordinary y⟩,
        SemanticsBridge.BehavioralStructural.ancestor_complete v.checked.2.1 hanc⟩
    · have hb := directScope_bound v source' b fit'.scopes shape fit'.structural.ordinary hids.concrete
        source'.objects.identities.directType[y]
      have hpos : 0 < ((List.finRange o').filter fun z =>
          source'.objects.identities.directType[z] == source'.objects.identities.directType[y]).length :=
        List.length_pos_iff_exists_mem.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, by simp⟩⟩
      exact decide_eq_true (Nat.lt_of_lt_of_le hpos hb)
  have h1Type : source'.objects.identities.directType[(mech2Objs source' decl)[π ⟨i, hiM⟩]] = decl :=
    beq_iff_eq.mp (List.mem_filter.mp (show _ ∈ mech2Objs source' decl from List.getElem_mem _)).2
  have h2Type : source'.objects.identities.directType[(mech2Objs source' decl)[π ⟨i + 1, hi1M⟩]] = decl :=
    beq_iff_eq.mp (List.mem_filter.mp (show _ ∈ mech2Objs source' decl from List.getElem_mem _)).2
  have hpoolMem : ∀ y : Fin o', [Atom.object source'.objects.identities.ids[y]] ∈
      (directPool source'.objects.identities.directType[y]).eval
        (symmetrySchema v table plan) b.bitwidth target.unfold [] j := by
    intro y
    change _ ∈ ((target.unfold.state j).signatures[signatureId _]?.getD []).map _
    have hqLt : signatureId source'.objects.identities.directType[y] < k + 1 := by simp [signatureId]; omega
    rw [(hag j).1 _ (by rw [hbaseLen]; exact hqLt), encode_unfold, encode_direct]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, by simp⟩, rfl⟩, rfl⟩
  exact ⟨y1, y2, rfl, hp1m, hp2m, hmemActive _ y1 h1Type hp1m, hmemActive _ y2 h2Type hp2m,
    hpoolMem y1, hpoolMem y2⟩

private theorem mech2_temporalOrderFacts_holds (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (p : Fin k) (shape : PrimitiveShape v)
    (source' : ObservedLasso k o' steps) (fit' : Fits v p source' b)
    (valid' : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source'))
    (assign : ∀ e : SymmetryEntry k, e ∈ symmetryPlan v table b → EntrySlots source' e)
    (heverSeed : ∀ x : Fin o',
      symmetryPruneSeed (symmetryPlan v table b) source'.objects.identities.directType[x] = true →
      ∃ t : Nat, (source'.objects.at t).live[x] = true)
    (decl : Fin k) (startSig : Nat) (c : Fin k) (slotCount : Nat) (pruneUnused : Bool)
    (tieBreak : TemporalTieBreak k)
    (he : (⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩ : SymmetryEntry k) ∈
      symmetryPlan v table b)
    (π : Equiv.Perm (Fin (mech2Objs source' decl).length))
    (hslotsEq : (assign ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩ he).slots =
      mech2SlotsFromPerm source' decl slotCount π)
    (hπ : Mech2OrderedProp source' decl tieBreak π) :
    let plan := symmetryPlan v table b
    let target := attachSymmetrySlots (encode source') (plan.flatMap (slotsFor plan assign))
    ∀ f ∈ temporalOrderFacts v decl startSig slotCount pruneUnused tieBreak,
      f.Holds (symmetrySchema v table plan) b.bitwidth target.unfold [] 0 := by
  intro plan target f hfe
  let e : SymmetryEntry k := ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩
  have hids := completeIdentities_restrict v p source' valid'.identities
  have hext := extendedSchema_symmetrySchema v table plan
  have hbaseLen : (schemaFor v table).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  let rep := encode_rep v source' fit'.structural.unique hids.root_type hids.root_only
  have hag : TraceBaseAgrees (schemaFor v table).declarations.signatures.length
      (encode source').unfold target.unfold := by
    rw [hbaseLen]; exact attachSymmetrySlots_baseAgrees source' (plan.flatMap (slotsFor plan assign))
  have hcls := buildSymmetryPlan_mem_classify v (staticChainTable v table) b (k + 1) (List.finRange k) e he
  obtain ⟨_, _, _, _, hpar, hstrict, hnonstrict⟩ := classifyDecl_temporalOrder_props v table b hcls
  have heStart : e.startSig = startSig := rfl
  have hslotCountEq : e.slotCount = slotCount := rfl
  simp only [temporalOrderFacts, List.mem_append] at hfe
  rcases hfe with (hprune | hpack) | hadj
  · -- Ever-live pruning fact (when `pruneUnused = true`)
    cases hpu : pruneUnused with
    | false => simp [hpu] at hprune
    | true =>
      simp only [hpu, ↓reduceIte, List.mem_singleton] at hprune
      subst f
      change (Formula.all _ _).fold (formulaAlgebra _ _ _) (fun _ _ _ => False) [] [] 0
      rw [formula_fold_all _ _ _ _ (.unary .eventually (.subset _ _)),
        Formula.fold_unary _ _ _ _ (.subset _ _)]
      intro atom hatom
      change [atom] ∈ ((target.unfold.state 0).signatures[signatureId decl]?.getD []).map _ at hatom
      have hdLt : signatureId decl < k + 1 := by simp [signatureId]; omega
      rw [(hag 0).1 (signatureId decl) (by rw [hbaseLen]; exact hdLt), encode_unfold, encode_direct] at hatom
      obtain ⟨a, ha, haEq⟩ := List.mem_map.mp hatom
      have hatomEq : atom = Atom.object a := (List.cons.inj haEq).1.symm
      subst atom
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      have hxType : source'.objects.identities.directType[x] = decl :=
        beq_iff_eq.mp (List.mem_filter.mp hx).2
      obtain ⟨t, ht⟩ := heverSeed x (List.any_eq_true.mpr ⟨e, he, by simp [e, hxType, hpu]⟩)
      refine ⟨t, Nat.zero_le t, ?_⟩
      intro row hrow
      change row ∈ [[Atom.object source'.objects.identities.ids[x]]] at hrow
      rw [List.mem_singleton.mp hrow]
      have hliveEq : (live v).eval (symmetrySchema v table plan) b.bitwidth target.unfold
          [Atom.object source'.objects.identities.ids[x]] t =
          (live v).eval (schema v) b.bitwidth (encode source').unfold
            [Atom.object source'.objects.identities.ids[x]] t := by
        change (live v).eval (symmetrySchema v table plan) b.bitwidth target.unfold
            [Atom.object source'.objects.identities.ids[x]] t =
          (live v).eval (schemaFor v table) b.bitwidth (encode source').unfold
            [Atom.object source'.objects.identities.ids[x]] t
        exact rel_eval_eq_of_extended (schemaFor v table) (symmetrySchema v table plan) hext b.bitwidth
          (encode source').unfold target.unfold hag 1 0 (live v) (live_typeOf_isSome v table 1)
          [Atom.object source'.objects.identities.ids[x]] t [] [] (fun _ h => by omega)
      rw [hliveEq]
      exact (rep.live_meaning b.bitwidth _ t _).mpr ⟨x, ht, rfl⟩
  · -- Static prefix packing
    apply prefixPacking_holds _ _ _ startSig slotCount ?_ f hpack
    intro i hi hnext
    rw [show startSig + i + 1 = e.startSig + (i + 1) by rw [heStart]; omega,
      attachSymmetrySlots_slot_getElem? v table b source' assign 0 he (by omega : i + 1 < e.slotCount),
      hslotsEq] at hnext
    rw [← heStart,
      attachSymmetrySlots_slot_getElem? v table b source' assign 0 he (by omega : i < e.slotCount),
      hslotsEq]
    simp only [mech2SlotsFromPerm, List.getElem?_map, List.getElem?_range (by omega : i + 1 < slotCount),
      List.getElem?_range (by omega : i < slotCount), Option.map_some, Option.getD_some] at hnext ⊢
    split at hnext
    · next hlt1 =>
      have hlt0 : i < (mech2Objs source' decl).length := by omega
      simp [hlt0]
    · simp at hnext
  · -- Adjacent pure-future `Releases` ordering fact
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hadj
    have hiLt : i < slotCount - 1 := List.mem_range.mp hi
    have hprevAlive : ∀ t, (slotAlive v (startSig + i)).Holds (symmetrySchema v table plan)
        b.bitwidth target.unfold [] t ↔
        ∃ hiM : i < (mech2Objs source' decl).length,
          (source'.objects.at t).live[(mech2Objs source' decl)[π ⟨i, hiM⟩]] = true :=
      fun t => mech2_slotAlive_iff v table b source' assign fit'.structural.unique hids.root_type
        hids.root_only decl startSig c slotCount pruneUnused tieBreak he π hslotsEq (by omega) t
    have hcurrAlive : ∀ t, (slotAlive v (startSig + i + 1)).Holds (symmetrySchema v table plan)
        b.bitwidth target.unfold [] t ↔
        ∃ hi1M : i + 1 < (mech2Objs source' decl).length,
          (source'.objects.at t).live[(mech2Objs source' decl)[π ⟨i + 1, hi1M⟩]] = true := by
      intro t
      rw [show startSig + i + 1 = startSig + (i + 1) by omega]
      exact mech2_slotAlive_iff v table b source' assign fit'.structural.unique hids.root_type
        hids.root_only decl startSig c slotCount pruneUnused tieBreak he π hslotsEq (by omega) t
    cases tieBreak with
    | none =>
      dsimp only [adjacentOrderFact, slotAlive]
      change (Formula.binary .releases _ _).fold (formulaAlgebra _ _ _) (fun _ _ _ => False) [] [] 0
      rw [Formula.fold_binary _ _ _ _ _ (.mult _ _) (.binary .implies (.mult _ _) (.mult _ _)),
        Formula.fold_binary _ _ _ _ _ (.mult _ _) (.mult _ _)]
      intro j _ hbefore hcurr
      obtain ⟨hi1M, hcurrLive⟩ := (hcurrAlive j).mp hcurr
      have hiM : i < (mech2Objs source' decl).length := Nat.lt_of_succ_lt hi1M
      have hres := hπ i hi1M j (fun u hu hpu => hbefore u (Nat.zero_le u) hu ((hprevAlive u).mpr ⟨hiM, hpu⟩)) hcurrLive
      exact (hprevAlive j).mpr ⟨hiM, hres⟩
    | strictParents ps =>
      dsimp only [adjacentOrderFact, slotAlive]
      change (Formula.binary .releases _ _).fold (formulaAlgebra _ _ _) (fun _ _ _ => False) [] [] 0
      rw [Formula.fold_binary _ _ _ _ _ (.mult _ _)
          (.binary .implies (.mult _ _) (.binary .conj (.mult _ _) (.subset _ _))),
        Formula.fold_binary _ _ _ _ _ (.mult _ _) (.binary .conj (.mult _ _) (.subset _ _)),
        Formula.fold_binary _ _ _ _ _ (.mult _ _) (.subset _ _)]
      intro j _ hbefore hcurr
      obtain ⟨hi1M, hcurrLive⟩ := (hcurrAlive j).mp hcurr
      have hiM : i < (mech2Objs source' decl).length := Nat.lt_of_succ_lt hi1M
      have hrelS := (Clafer.Behavioral.SymmetryBreaking.firstAppearOrderedRel_iff_simple _ _ _).mp (hπ i hi1M)
      have hres := hrelS j (fun u hu hpu => hbefore u (Nat.zero_le u) hu ((hprevAlive u).mpr ⟨hiM, hpu⟩)) hcurrLive
      refine ⟨(hprevAlive j).mpr ⟨hiM, hres.1⟩, ?_⟩
      intro row hrow
      obtain ⟨hps, _, _⟩ := hstrict ps rfl
      obtain ⟨y1, y2, rfl, hp1m, hp2m, hq1Mem, hq2Mem, hy1Pool, hy2Pool⟩ :=
        mech2_parentPair_eval v table b p shape source' fit' valid' assign decl startSig c
          slotCount pruneUnused (.strictParents ps) he hpar π hslotsEq ps hps hiLt j hi1M row hrow
      have hltIdx : ps.idxOf source'.objects.identities.directType[y1] <
          ps.idxOf source'.objects.identities.directType[y2] := by
        have h := hres.2
        change mech2ParentIdx source' ps (mech2Objs source' decl)[π ⟨i, hiM⟩] <
          mech2ParentIdx source' ps (mech2Objs source' decl)[π ⟨i + 1, hi1M⟩] at h
        dsimp only [mech2ParentIdx] at h
        rw [hp1m, hp2m] at h
        exact h
      have hq1Lt := List.idxOf_lt_length_iff.mpr hq1Mem
      have hq2Lt := List.idxOf_lt_length_iff.mpr hq2Mem
      exact parentOrderLt_mem_of_lt
        (by rw [List.getElem?_eq_getElem hq1Lt, List.getElem_idxOf hq1Lt])
        (by rw [List.getElem?_eq_getElem hq2Lt, List.getElem_idxOf hq2Lt])
        hltIdx hy1Pool hy2Pool
    | nonStrictParents ps =>
      dsimp only [adjacentOrderFact, slotAlive]
      change (Formula.binary .releases _ _).fold (formulaAlgebra _ _ _) (fun _ _ _ => False) [] [] 0
      rw [Formula.fold_binary _ _ _ _ _ (.mult _ _)
          (.binary .implies (.mult _ _) (.binary .conj (.mult _ _) (.subset _ _))),
        Formula.fold_binary _ _ _ _ _ (.mult _ _) (.binary .conj (.mult _ _) (.subset _ _)),
        Formula.fold_binary _ _ _ _ _ (.mult _ _) (.subset _ _)]
      intro j _ hbefore hcurr
      obtain ⟨hi1M, hcurrLive⟩ := (hcurrAlive j).mp hcurr
      have hiM : i < (mech2Objs source' decl).length := Nat.lt_of_succ_lt hi1M
      have hrelS := (Clafer.Behavioral.SymmetryBreaking.firstAppearOrderedRel_iff_simple _ _ _).mp (hπ i hi1M)
      have hres := hrelS j (fun u hu hpu => hbefore u (Nat.zero_le u) hu ((hprevAlive u).mpr ⟨hiM, hpu⟩)) hcurrLive
      refine ⟨(hprevAlive j).mpr ⟨hiM, hres.1⟩, ?_⟩
      intro row hrow
      have hps := hnonstrict ps rfl
      obtain ⟨y1, y2, rfl, hp1m, hp2m, hq1Mem, hq2Mem, hy1Pool, hy2Pool⟩ :=
        mech2_parentPair_eval v table b p shape source' fit' valid' assign decl startSig c
          slotCount pruneUnused (.nonStrictParents ps) he hpar π hslotsEq ps hps hiLt j hi1M row hrow
      have hleIdx : ps.idxOf source'.objects.identities.directType[y1] ≤
          ps.idxOf source'.objects.identities.directType[y2] := by
        have h := hres.2
        change mech2ParentIdx source' ps (mech2Objs source' decl)[π ⟨i, hiM⟩] ≤
          mech2ParentIdx source' ps (mech2Objs source' decl)[π ⟨i + 1, hi1M⟩] at h
        dsimp only [mech2ParentIdx] at h
        rw [hp1m, hp2m] at h
        exact h
      have hq1Lt := List.idxOf_lt_length_iff.mpr hq1Mem
      have hq2Lt := List.idxOf_lt_length_iff.mpr hq2Mem
      exact parentOrderLe_mem_of_le
        (by rw [List.getElem?_eq_getElem hq1Lt, List.getElem_idxOf hq1Lt])
        (by rw [List.getElem?_eq_getElem hq2Lt, List.getElem_idxOf hq2Lt])
        hleIdx hy1Pool hy2Pool

/-! ## Complete assembly: canonical slot assignment and `compiledWithSymmetryBreaking_complete` -/

private theorem symmetryFacts_holds_of_pruned (v : Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k) (b : Bounds)
    (p : Fin k) (shape : PrimitiveShape v)
    (source' : ObservedLasso k o' steps) (fit' : Fits v p source' b)
    (valid' : Clafer.Behavioral.Structural.Valid
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source'))
    (hmod' : Clafer.Behavioral.Modifiers.Holds
      (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source')
      (SemanticsBridge.Behavioral.Modifiers.declared table))
    (heverSeed : ∀ x : Fin o',
      symmetryPruneSeed (symmetryPlan v table b) source'.objects.identities.directType[x] = true →
      ∃ t : Nat, (source'.objects.at t).live[x] = true) :
    let plan := symmetryPlan v table b
    ∃ (assign : ∀ e : SymmetryEntry k, e ∈ plan → EntrySlots source' e),
      let target := attachSymmetrySlots (encode source') (plan.flatMap (slotsFor plan assign))
      ∀ f ∈ symmetryFacts v plan, f.Holds (symmetrySchema v table plan) b.bitwidth target.unfold [] 0 := by
  intro plan
  have hids := completeIdentities_restrict v p source' valid'.identities
  have hexEntry : ∀ e (he : e ∈ plan),
      ∃ (es : EntrySlots source' e),
        match e.kind with
        | .staticPartition _ _ slices =>
          es.slots = mech1Slots source' e.decl slices
        | .temporalOrder _ slotCount _ tieBreak =>
          ∃ π : Equiv.Perm (Fin (mech2Objs source' e.decl).length),
            es.slots = mech2SlotsFromPerm source' e.decl slotCount π ∧
            Mech2OrderedProp source' e.decl tieBreak π := by
    intro e he
    rcases e with ⟨decl, startSig, kind⟩
    cases kind with
    | staticPartition c upper slices =>
      have heverD : ∀ x : Fin o', source'.objects.identities.directType[x] = decl →
          ∃ t : Nat, (source'.objects.at t).live[x] = true := by
        intro x hx
        apply heverSeed x
        unfold symmetryPruneSeed
        exact List.any_eq_true.mpr ⟨⟨decl, startSig, .staticPartition c upper slices⟩, he, by simp [hx]⟩
      exact ⟨mech1_entrySlots v table b p shape source' fit' valid' hmod'
        ⟨decl, startSig, .staticPartition c upper slices⟩ he rfl heverD, rfl⟩
    | temporalOrder c slotCount pruneUnused tieBreak =>
      have hcls := buildSymmetryPlan_mem_classify v (staticChainTable v table) b (k + 1) (List.finRange k)
        ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩ he
      obtain ⟨_, _, _, hscEq, _, _, _⟩ := classifyDecl_temporalOrder_props v table b hcls
      have hbound : (mech2Objs source' decl).length ≤ slotCount := by
        rw [hscEq]
        exact directScope_bound v source' b fit'.scopes shape fit'.structural.ordinary hids.concrete decl
      obtain ⟨π, hπ⟩ := mech2_exists_perm v table b p shape source' fit' valid'
        ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩ he rfl
      refine ⟨mech2_entrySlots source' ⟨decl, startSig, .temporalOrder c slotCount pruneUnused tieBreak⟩
        slotCount rfl hbound fit'.structural.unique π, π, rfl, hπ⟩
  let assign : ∀ e : SymmetryEntry k, e ∈ plan → EntrySlots source' e :=
    fun e he => Classical.choose (hexEntry e he)
  have hassignSpec := fun e he => Classical.choose_spec (hexEntry e he)
  refine ⟨assign, ?_⟩
  intro target f hf
  obtain ⟨e, he, hfe⟩ := List.mem_flatMap.mp hf
  have hspec := hassignSpec e he
  unfold entryFacts at hfe
  rcases e with ⟨decl, startSig, kind⟩
  cases kind with
  | staticPartition c upper slices =>
    let e : SymmetryEntry k := ⟨decl, startSig, .staticPartition c upper slices⟩
    have hslotsEq : (assign e he).slots = mech1Slots source' e.decl slices := hspec
    have hcls := buildSymmetryPlan_mem_classify v (staticChainTable v table) b (k + 1) (List.finRange k) e he
    obtain ⟨_, _, _, _, hchain, _, _⟩ := classifyDecl_staticPartition_props v table b hcls
    have hallLive0 : ∀ x : Fin o', source'.objects.identities.directType[x] = e.decl →
        (source'.objects.at 0).live[x] = true := by
      intro x hx
      obtain ⟨t₀, ht₀⟩ := heverSeed x (List.any_eq_true.mpr ⟨e, he, by simp [e, hx]⟩)
      exact Clafer.Behavioral.CapacityBounds.staticFinalChain_always_live
        (SemanticsBridge.BehavioralStructural.interpret v.core) (completeTrace v p source')
        (SemanticsBridge.Behavioral.Modifiers.declared table) valid' hmod'
        (staticChain_sound v table e.decl hchain) (Sum.inl x) (hx ▸ Relation.ReflTransGen.refl) ⟨t₀, ht₀⟩ 0
    have hlenEq : (mech1Slots source' e.decl slices).length = e.slotCount := by
      rw [← hslotsEq, (assign e he).length_eq]
    exact mech1_slicesFacts_holds v table b source' assign fit'.structural.unique hids.root_type
      hids.root_only b.bitwidth e he hallLive0 e.startSig slices (fun i hi => by
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.add_sub_cancel_left, hslotsEq]) f hfe
  | temporalOrder c slotCount pruneUnused tieBreak =>
    obtain ⟨π, hslotsEq, hπ⟩ := hspec
    exact mech2_temporalOrderFacts_holds v table b p shape source' fit' valid' assign heverSeed
      decl startSig c slotCount pruneUnused tieBreak he π hslotsEq hπ f hfe

private theorem formula_holds_of_declarations_eq {s₁ s₂ : Schema}
    (hdecl : s₁.declarations = s₂.declarations) (w : Nat) (τ : Trace) (env : Environment)
    (t : Nat) (f : Formula) (lets : LetEnv := []) :
    f.Holds s₁ w τ env t lets ↔ f.Holds s₂ w τ env t lets := by
  have huniv : ∀ st : State, State.universe s₁ w st = State.universe s₂ w st := fun st => by
    simp [State.universe, hdecl]
  have hrelAlg : relationAlgebra s₁ w τ = relationAlgebra s₂ w τ := by
    simp [relationAlgebra, huniv]
  have hrel : ∀ (r : Rel) env' t' lets', r.eval s₁ w τ env' t' lets' = r.eval s₂ w τ env' t' lets' := by
    intro r env' t' lets'; simp [Rel.eval, hrelAlg]
  have hint : ∀ (n : Integer) env' t' lets', n.eval s₁ w τ env' t' lets' = n.eval s₂ w τ env' t' lets' := by
    intro n env' t' lets'; simp [Integer.eval, hrel]
  have hformAlg : formulaAlgebra s₁ w τ = formulaAlgebra s₂ w τ := by
    simp [formulaAlgebra, hrel, hint]
  simp [Formula.Holds, hformAlg]

/-! ## Public completeness theorems -/

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Bounded completeness of symmetry-broken compilation: every source witness
fitting `b` prunes never-live ghost atoms in eligible subtrees (preserving all
live observations and `SourceResult`) and admits a canonical Mechanism 1 + 2
sibling-slot assignment whose encoded Alloy target satisfies the full
symmetry-broken module `compileWithSymmetryBreaking`. -/
theorem compiledWithSymmetryBreaking_complete (r : Request k) (b : Bounds) (fuel : Nat) (c : Compiled)
    (success : compileWithSymmetryBreaking r b fuel = .ok c)
    (p : Fin k) (primitive : (r.model.structural.core.structural.get p).origin = .integer)
    (source : ObservedLasso k o steps) (fit : Fits r.model.structural p source b)
    (satisfies : SourceResult r completeIntegers (completeTrace r.model.structural p source)) :
    ∃ (o' : Nat) (source' : ObservedLasso k o' steps) (emb : Fin o' ↪ Fin o) (target : Lasso),
      Lasso.Satisfies c.module.raw target ∧
      eraseSymmetrySlots k target = encode source' ∧
      ObservesCompletion r.model.structural p source' (completeTrace r.model.structural p source)
        completeIntegers (emb.trans ⟨Sum.inl, Sum.inl_injective⟩) := by
  obtain ⟨base, hbase, hcases⟩ := compileWithSymmetryBreaking_base r b fuel c success
  obtain ⟨out⟩ := compile_output r b fuel base hbase
  have hbaseSchema : base.module.raw.schema =
      schemaFor r.model.structural r.model.modifiers (scopeCaps r.model.structural b) := by
    rw [out.module_eq]; rfl
  have hbaseScopes : base.module.raw.command.scopes = scopes r.model.structural b := by
    rw [out.module_eq]; rfl
  have hbaseBw : base.module.raw.command.bitwidth = b.bitwidth := by
    rw [out.module_eq]; rfl
  rcases hcases with ⟨_, rfl⟩ | ⟨_, hModEq, _⟩
  · -- Empty symmetry plan: `c = base`, `encode source` already satisfies `c`!
    have hsat := compiled_complete r b fuel c hbase p primitive source fit satisfies
    have hEraseEq : eraseSymmetrySlots k (encode source) = encode source := by
      have h := eraseSymmetrySlots_attachSymmetrySlots source []
      have heq : attachSymmetrySlots (encode source) [] = encode source := by
        cases h' : encode source with
        | mk inv frs lp hne hlv =>
          simp only [attachSymmetrySlots]
          congr 1
          rw [List.map_congr_left (g := id) (fun fr _ => by
            change { fr with signatures := fr.signatures ++ [] } = fr
            simp), List.map_id]
      rwa [heq] at h
    exact ⟨o, source, Function.Embedding.refl _, encode source, hsat, hEraseEq,
      observesCompletion_self r.model.structural p source⟩
  · let v := r.model.structural
    let table := r.model.modifiers
    let plan := symmetryPlan v table b
    let caps := scopeCaps v b
    obtain ⟨sourceModel, _⟩ := (sourceResult_iff r completeIntegers _).mp satisfies
    obtain ⟨valid, _, _⟩ := (sourceModel_satisfies r.model completeIntegers _).mp sourceModel
    let keep := symmetryKeep v plan source
    have hroot : keep source.objects.identities.root = true := symmetryKeep_root v p plan source valid
    have hpar : ∀ x y, source.objects.identities.parent[x] = some y →
        keep x = true → keep y = true := symmetryKeep_parent v p plan source valid
    have hlive : ∀ t x, (source.objects.at t).live[x] = true → keep x = true :=
      symmetryKeep_live v plan source
    have hexact : ∀ x (a : Fin k), a ∈ v.analysis.ancestors[source.objects.identities.directType[x]] →
        (declaredScope v b a).exact = true → keep x = true :=
      symmetryKeep_exact v table b source
    let source' := pruneObservedLasso source keep hroot hpar
    have hobs := prune_observesCompletion source keep v p hroot hpar hlive
    have hfit' := prune_fits source keep v p b fit hroot hpar hlive hexact
    have hsat' := hobs.sourceResult r satisfies
    obtain ⟨sourceModel', _⟩ := (sourceResult_iff r completeIntegers _).mp hsat'
    obtain ⟨valid', hmod', _⟩ := (sourceModel_satisfies r.model completeIntegers _).mp sourceModel'
    have hbaseSat' := compiled_complete r b fuel base hbase p primitive source' hfit' hsat'
    have shape := (validateBounds_properties v b out.bounds).1
    have heverSeed : ∀ x : Fin (pruneSize keep),
        symmetryPruneSeed plan source'.objects.identities.directType[x] = true →
        ∃ t : Nat, (source'.objects.at t).live[x] = true :=
      fun x hx => symmetryKeep_everLive_of_seed v plan source hroot hpar x hx
    obtain ⟨assign, hsymHolds⟩ := symmetryFacts_holds_of_pruned v table b p shape source' hfit'
      valid' hmod' heverSeed
    let extra := plan.flatMap (slotsFor plan assign)
    let target := attachSymmetrySlots (encode source') extra
    have hext := extendedSchema_symmetrySchema v table plan caps
    have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
      simp [schemaFor, schema]
    have hag : TraceBaseAgrees (schemaFor v table caps).declarations.signatures.length
        (encode source').unfold target.unfold := by
      rw [hbaseLen]; exact attachSymmetrySlots_baseAgrees source' extra
    have hTypedBase := base.module.typed
    simp only [Module.wellTyped, Bool.and_eq_true, List.all_eq_true] at hTypedBase
    refine ⟨pruneSize keep, source', pruneEmb keep, target, ?_,
      eraseSymmetrySlots_attachSymmetrySlots source' extra, hobs⟩
    refine ⟨?_, ?_⟩
    · -- `target.Fits c.module.raw.command`
      rw [hModEq]
      exact attachSymmetrySlots_fits source' extra _ hbaseSat'.1
    · -- `Satisfies c.module.raw target.unfold`
      have hBaseS := hbaseSat'.2
      rw [hModEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hModEq]; exact c.module.typed
      · rw [← hModEq]; exact c.module.bounded
      · exact attachSymmetrySlots_declarations v table b source' assign caps (hbaseSchema ▸ hBaseS.2.2.1)
      · exact attachSymmetrySlots_inScope v table b source' assign (hbaseScopes ▸ hBaseS.2.2.2.1)
      · intro f hf
        rcases List.mem_append.mp hf with hbaseF | hsymF
        · have hfTyped : f.wellTyped (schemaFor v table caps) 0 = true := by
            rw [← hbaseSchema]; exact hTypedBase.1.2 f hbaseF
          have hiff := formula_holds_defined_iff_of_extended (schemaFor v table caps)
            (symmetrySchema v table plan caps) hext base.module.raw.command.bitwidth
            (encode source').unfold target.unfold hag f 0 0 hfTyped [] 0 [] []
            (fun _ hj => by omega)
          have hbF := hBaseS.2.2.2.2.1 f hbaseF
          rw [hbaseSchema] at hbF
          exact ⟨hiff.2.mpr hbF.1, hiff.1.mpr hbF.2⟩
        · exact ⟨symmetryFacts_defined v plan _ _ _ f hsymF,
            hbaseBw ▸ (formula_holds_of_declarations_eq
              (s₁ := symmetrySchema v table plan) (s₂ := symmetrySchema v table plan caps)
              rfl b.bitwidth target.unfold [] 0 f).mp (hsymHolds f hsymF)⟩
      · have hbodyTyped : base.module.raw.command.body.wellTyped (schemaFor v table caps) 0 = true := by
          rw [← hbaseSchema]; exact hTypedBase.2
        have hiff := formula_holds_defined_iff_of_extended (schemaFor v table caps)
          (symmetrySchema v table plan caps) hext base.module.raw.command.bitwidth
          (encode source').unfold target.unfold hag base.module.raw.command.body 0 0 hbodyTyped [] 0 [] []
          (fun _ hj => by omega)
        exact hiff.2.mpr (hbaseSchema ▸ hBaseS.2.2.2.2.2.1)
      · have hbodyTyped : base.module.raw.command.body.wellTyped (schemaFor v table caps) 0 = true := by
          rw [← hbaseSchema]; exact hTypedBase.2
        have hiff := formula_holds_defined_iff_of_extended (schemaFor v table caps)
          (symmetrySchema v table plan caps) hext base.module.raw.command.bitwidth
          (encode source').unfold target.unfold hag base.module.raw.command.body 0 0 hbodyTyped [] 0 [] []
          (fun _ hj => by omega)
        cases hkind : base.module.raw.command.kind with
        | run =>
          have hbC := hBaseS.2.2.2.2.2.2.1
          simp only [hkind, hbaseSchema] at hbC
          exact hiff.1.mpr hbC
        | check =>
          have hbC := hBaseS.2.2.2.2.2.2.1
          simp only [hkind, hbaseSchema] at hbC
          exact fun h => hbC (hiff.1.mp h)
      · intro t
        exact attachSymmetrySlots_scalarFields v table b source' base.module.raw.command.bitwidth t
          assign caps (hbaseSchema ▸ hBaseS.2.2.2.2.2.2.2 t)

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Bounded completeness of symmetry-broken compilation for an arbitrary source
carrier `U` and mathematical integer realization `R`. -/
theorem compiledWithSymmetryBreaking_complete_observed {U : Type}
    (r : Request k) (b : Bounds) (fuel : Nat) (c : Compiled)
    (success : compileWithSymmetryBreaking r b fuel = .ok c)
    (p : Fin k) (primitive : (r.model.structural.core.structural.get p).origin = .integer)
    (source : ObservedLasso k o steps) (fit : Fits r.model.structural p source b)
    (τ : Clafer.Behavioral.Trace (Fin k) U) (R : Clafer.Constraints.IntegerRealization U)
    (objects : Fin o ↪ U)
    (observed : ObservesCompletion r.model.structural p source τ R objects)
    (satisfies : SourceResult r R τ) :
    ∃ (o' : Nat) (source' : ObservedLasso k o' steps) (emb : Fin o' ↪ Fin o) (target : Lasso),
      Lasso.Satisfies c.module.raw target ∧
      eraseSymmetrySlots k target = encode source' ∧
      ObservesCompletion r.model.structural p source' τ R (emb.trans objects) := by
  obtain ⟨o', source', emb, target, hsat, herase, hobsSelf⟩ :=
    compiledWithSymmetryBreaking_complete r b fuel c success p primitive source fit
      (observed.sourceResult r satisfies)
  refine ⟨o', source', emb, target, hsat, herase, ?_⟩
  exact {
    disjoint := fun i => observed.disjoint (emb i)
    root := by
      have h := hobsSelf.root
      change Sum.inl (emb source'.objects.identities.root) = Sum.inl source.objects.identities.root at h
      change objects (emb source'.objects.identities.root) = τ.identities.root
      rw [Sum.inl.inj h]
      exact observed.root
    objectType := fun i => by
      have h := hobsSelf.objectType i
      change source.objects.identities.directType[emb i] = source'.objects.identities.directType[i] at h
      rw [← h]
      exact observed.objectType (emb i)
    integerType := observed.integerType
    objectParent := fun i => by
      have h := hobsSelf.objectParent i
      change (source.objects.identities.parent[emb i]).map Sum.inl =
        (source'.objects.identities.parent[i]).map (fun j => Sum.inl (emb j)) at h
      have hp : source.objects.identities.parent[emb i] = (source'.objects.identities.parent[i]).map emb := by
        cases h1 : source.objects.identities.parent[emb i] <;>
          cases h2 : source'.objects.identities.parent[i] <;> simp_all
      change τ.identities.parent (objects (emb i)) = _
      rw [observed.objectParent (emb i), hp]
      simp [Option.map_map, Function.comp_def]
    integerParent := fun z => by
      have h := hobsSelf.root
      change Sum.inl (emb source'.objects.identities.root) = Sum.inl source.objects.identities.root at h
      change τ.identities.parent (R.encode z) = some (objects (emb source'.objects.identities.root))
      rw [Sum.inl.inj h]
      exact observed.integerParent z
    objectLive := fun t i => by
      have h := hobsSelf.objectLive t i
      change (source.objects.at t).live[emb i] = true ↔ (source'.objects.at t).live[i] = true at h
      rw [← h]
      exact observed.objectLive t (emb i)
    integerLive := observed.integerLive
    objectReferences := fun t d i j => by
      have h := hobsSelf.objectReferences t d i j
      change (d, emb i, emb j) ∈ (source.objects.at t).references ↔
        (d, i, j) ∈ (source'.objects.at t).references at h
      rw [← h]
      exact observed.objectReferences t d (emb i) (emb j)
    scalarReferences := fun t d i z => by
      have hsc := observed.scalarReferences t d (emb i) z
      have hscSelf := hobsSelf.scalarReferences t d i z
      change ((r.model.structural.core.structural.get d).reference.target = some p ∧
          (source.objects.at t).live[emb i] = true ∧
          (SemanticsBridge.BehavioralStructural.interpret r.model.structural.core).toEffectiveCore.Ancestor
            source.objects.identities.directType[emb i] d ∧
          (source.valuesAt t)[emb i] = z) ↔ _ at hscSelf
      exact hsc.trans hscSelf
    integerReferences := observed.integerReferences
    liveCovered := fun t y hy => by
      rcases observed.liveCovered t y hy with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · have hxLive : Sum.inl x ∈ (completeTrace r.model.structural p source).live t :=
          (observed.objectLive t x).mp hy
        rcases hobsSelf.liveCovered t (Sum.inl x) hxLive with ⟨i, hi⟩ | ⟨z, hz⟩
        · exact Or.inl ⟨i, by change objects (emb i) = objects x; rw [Sum.inl.inj hi]⟩
        · cases hz
      · exact Or.inr ⟨z, rfl⟩
  }

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Combined soundness and bounded completeness of `compileWithSymmetryBreaking`:
- Soundness: any satisfying symmetry-broken lasso decodes (after erasing slot
  subsignatures) to a genuine `SourceResult` witness.
- Bounded completeness: any fitting `SourceResult` witness is realized by a
  satisfying symmetry-broken lasso. -/
theorem compiledWithSymmetryBreaking_sound_and_complete (r : Request k) (b : Bounds) (fuel : Nat)
    (c : Compiled) (success : compileWithSymmetryBreaking r b fuel = .ok c)
    (p : Fin k) (primitive : (r.model.structural.core.structural.get p).origin = .integer) :
    (∀ target : Lasso, Lasso.Satisfies c.module.raw target →
      ∃ decoded : Σ o steps, ObservedLasso k o steps,
        decode r.model.structural (eraseSymmetrySlots k target) = .ok decoded ∧
        SourceResult r completeIntegers (completeTrace r.model.structural p decoded.2.2)) ∧
    (∀ (o steps : Nat) (source : ObservedLasso k o steps),
      Fits r.model.structural p source b →
      SourceResult r completeIntegers (completeTrace r.model.structural p source) →
      ∃ target : Lasso, Lasso.Satisfies c.module.raw target) := by
  refine ⟨fun target hsat => compiledWithSymmetryBreaking_sound r b fuel c success p primitive target hsat.2,
    fun _ _ source hfit hsat => ?_⟩
  obtain ⟨_, _, _, target, hsatT, _, _⟩ :=
    compiledWithSymmetryBreaking_complete r b fuel c success p primitive source hfit hsat
  exact ⟨target, hsatT⟩

end ClaferCompiler.Correctness.Behavioral.Full
