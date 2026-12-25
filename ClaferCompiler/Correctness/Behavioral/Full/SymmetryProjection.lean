module

public import ClaferCompiler.Backend.Alloy.Behavioral.Full.SymmetryBreaking
public import ClaferCompiler.Correctness.Behavioral.Full.CompilerCorrectness

@[expose] public noncomputable section
namespace ClaferCompiler.Correctness.Behavioral.Full
open Backend.Alloy.Temporal
open Backend.Alloy.Behavioral.Full

/-! # Target projection and soundness of symmetry breaking (#180)

Proves that extending a base full-profile schema with disjoint `lone sig`
subsignatures under base direct-type signatures and adding symmetry-breaking
facts preserves every base relation, integer, and formula evaluation under
`eraseSymmetrySlots`, yielding `compiledWithSymmetryBreaking_sound`. -/

/-- Structural relation between a base temporal schema and a symmetry-extended
schema that keeps all base fields and signature indices `0..n-1` (up to
`isAbstract`) while appending only non-scalar child signatures (`parent = some p`,
`p < n`) at indices `≥ n`. -/
structure ExtendedSchema (base ext : Schema) : Prop where
  fields_eq : ext.declarations.fields = base.declarations.fields
  mutableFields_eq : ext.mutableFields = base.mutableFields
  sigs_le : base.declarations.signatures.length ≤ ext.declarations.signatures.length
  base_sig_parent : ∀ i < base.declarations.signatures.length,
    (ext.declarations.signatures[i]?).map Backend.Alloy.Signature.parent =
      (base.declarations.signatures[i]?).map Backend.Alloy.Signature.parent
  base_sig_scalar : ∀ i < base.declarations.signatures.length,
    (ext.declarations.signatures[i]?).map Backend.Alloy.Signature.scalar =
      (base.declarations.signatures[i]?).map Backend.Alloy.Signature.scalar
  base_sig_mult : ∀ i < base.declarations.signatures.length,
    (ext.declarations.signatures[i]?).map Backend.Alloy.Signature.multiplicity =
      (base.declarations.signatures[i]?).map Backend.Alloy.Signature.multiplicity
  base_sig_abstract : ∀ i < base.declarations.signatures.length,
    (base.declarations.signatures[i]?).map Backend.Alloy.Signature.isAbstract = some true →
      (ext.declarations.signatures[i]?).map Backend.Alloy.Signature.isAbstract = some true
  base_mutSig : ∀ i < base.declarations.signatures.length,
    ext.mutableSignatures[i]? = base.mutableSignatures[i]?
  extra_sig : ∀ i (sig : Backend.Alloy.Signature),
    base.declarations.signatures.length ≤ i →
    ext.declarations.signatures[i]? = some sig →
    (∃ p, p < base.declarations.signatures.length ∧ sig.parent = some p) ∧
    sig.scalar = false

theorem totalSlotCount_eq_flatMap (plan : List (SymmetryEntry k)) :
    (plan.flatMap entrySignatures).length = totalSlotCount plan := by
  have aux : ∀ (acc : Nat) (ps : List (SymmetryEntry k)),
      ps.foldl (fun a e => a + e.slotCount) acc = acc + (ps.flatMap entrySignatures).length := by
    intro acc ps
    induction ps generalizing acc with
    | nil => simp
    | cons e ps ih =>
      simp only [List.foldl_cons, List.flatMap_cons, List.length_append, entrySignatures,
        List.length_replicate]
      rw [ih]
      omega
  simpa [totalSlotCount] using (aux 0 plan).symm

theorem buildSymmetryPlan_mem_slotCount_pos (v : IR.BehavioralStructural.Validated k)
    (chain : Vector Bool k) (b : Bounds) (nextSig : Nat) (ds : List (Fin k))
    (e : SymmetryEntry k) (he : e ∈ buildSymmetryPlan v chain b nextSig ds) :
    0 < e.slotCount := by
  induction ds generalizing nextSig with
  | nil => simp [buildSymmetryPlan] at he
  | cons d ds ih =>
    simp only [buildSymmetryPlan, List.foldr_cons] at he
    cases hc : classifyDecl v chain b d with
    | none =>
      rw [hc] at he
      exact ih nextSig he
    | some kind =>
      rw [hc] at he
      simp only [List.mem_cons] at he
      rcases he with rfl | htail
      · unfold classifyDecl at hc
        split at hc
        · contradiction
        · dsimp only at hc
          split at hc
          · contradiction
          · cases hpar : (v.core.structural.get d).parent with
            | none => simp [hpar] at hc
            | some c =>
              simp only [hpar] at hc
              split at hc
              · contradiction
              · split at hc
                · next hk =>
                  cases hc
                  split at hk
                  · cases hup : (v.core.structural.get d).localBounds.upper with
                    | unbounded => simp [hup] at hk
                    | finite upper =>
                      simp only [hup] at hk
                      split at hk
                      · contradiction
                      · split at hk
                        · rename_i htot
                          cases hk
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at htot
                          exact htot.1
                        · contradiction
                  · contradiction
                · cases hc
                  change 0 < (directScope v b d).size
                  omega
      · exact ih _ htail

theorem extendedSchema_symmetrySchema (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k)
    (plan : List (SymmetryEntry k))
    (caps : Vector (Option Nat) k := Vector.replicate k none) :
    ExtendedSchema (schemaFor v table caps) (symmetrySchema v table plan caps) := by
  have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hmapLen :
      ((schemaFor v table caps).declarations.signatures.zipIdx.map fun (sig, i) =>
        if plan.any (fun e => signatureId e.decl == i) then { sig with isAbstract := true }
        else sig).length = (schemaFor v table caps).declarations.signatures.length := by
    simp
  have hbaseGet : ∀ i (hi : i < (schemaFor v table caps).declarations.signatures.length),
      (symmetrySchema v table plan caps).declarations.signatures[i]? =
        some (let sig := (schemaFor v table caps).declarations.signatures[i]
              if plan.any (fun e => signatureId e.decl == i) then { sig with isAbstract := true }
              else sig) := by
    intro i hi
    dsimp only [symmetrySchema]
    rw [List.getElem?_append_left (by simp [hi])]
    rw [List.getElem?_map, List.getElem?_zipIdx]
    simp [hi]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [symmetrySchema]
  · intro i hi
    rw [hbaseGet i hi, List.getElem?_eq_getElem hi]
    simp only [Option.map_some]
    split <;> rfl
  · intro i hi
    rw [hbaseGet i hi, List.getElem?_eq_getElem hi]
    simp only [Option.map_some]
    split <;> rfl
  · intro i hi
    rw [hbaseGet i hi, List.getElem?_eq_getElem hi]
    simp only [Option.map_some]
    split <;> rfl
  · intro i hi habs
    rw [hbaseGet i hi]
    rw [List.getElem?_eq_getElem hi] at habs
    simp only [Option.map_some, Option.some.injEq] at habs ⊢
    split
    · rfl
    · exact habs
  · intro i hi
    have hml : (schemaFor v table caps).mutableSignatures.length =
        (schemaFor v table caps).declarations.signatures.length := by
      simp [schemaFor, schema]
    dsimp only [symmetrySchema]
    rw [List.getElem?_append_left (by omega)]
  · intro i sig hge hget
    dsimp only [symmetrySchema] at hget
    rw [List.getElem?_append_right (by simp; omega)] at hget
    have hmem : sig ∈ plan.flatMap entrySignatures := List.mem_of_getElem? hget
    obtain ⟨e, _, hsig⟩ := List.mem_flatMap.mp hmem
    rw [entrySignatures, List.mem_replicate] at hsig
    rcases hsig with ⟨_, rfl⟩
    refine ⟨⟨signatureId e.decl, ?_, rfl⟩, rfl⟩
    rw [hbaseLen]
    unfold signatureId
    omega

/-! ### Preservation of relation, integer, and formula meaning across `ExtendedSchema` -/

private theorem zipIdx_filter_parent_none_eq (base ext : Schema)
    (hext : ExtendedSchema base ext) :
    (ext.declarations.signatures.zipIdx.filter fun (sig, _) => sig.parent.isNone).map Prod.snd =
    (base.declarations.signatures.zipIdx.filter fun (sig, _) => sig.parent.isNone).map Prod.snd := by
  have hlen := hext.sigs_le
  have htake : ext.declarations.signatures =
      ext.declarations.signatures.take base.declarations.signatures.length ++
      ext.declarations.signatures.drop base.declarations.signatures.length := by
    exact (List.take_append_drop _ _).symm
  have hlenTake : (ext.declarations.signatures.take base.declarations.signatures.length).length =
      base.declarations.signatures.length := by
    rw [List.length_take]; omega
  have haux : ∀ (l : List Backend.Alloy.Signature) (off : Nat),
      (∀ (j : Nat) (s : Backend.Alloy.Signature), l[j]? = some s → s.parent.isNone = false) →
      (l.zipIdx off).filter (fun (sig, _) => sig.parent.isNone) = [] := by
    intro l off hall
    induction l generalizing off with
    | nil => rfl
    | cons s ls ih =>
      have hs : s.parent.isNone = false := hall 0 s rfl
      simp only [List.zipIdx_cons, List.filter_cons, hs, Bool.false_eq_true, ↓reduceIte]
      exact ih (off + 1) (fun j s' hj => hall (j + 1) s' hj)
  have hdrop :
      ((ext.declarations.signatures.drop base.declarations.signatures.length).zipIdx
        base.declarations.signatures.length).filter (fun (sig, _) => sig.parent.isNone) = [] := by
    apply haux
    intro j s hj
    rw [List.getElem?_drop] at hj
    obtain ⟨⟨p, _, hp⟩, _⟩ := hext.extra_sig (base.declarations.signatures.length + j) s (Nat.le_add_right _ _) hj
    simp [hp]
  have htakeEq :
      ((ext.declarations.signatures.take base.declarations.signatures.length).zipIdx.filter
        fun (sig, _) => sig.parent.isNone).map Prod.snd =
      (base.declarations.signatures.zipIdx.filter fun (sig, _) => sig.parent.isNone).map Prod.snd := by
    have hgen : ∀ (n : Nat) (as bs : List Backend.Alloy.Signature) (off : Nat),
        as.length = n → bs.length = n →
        (∀ j < n, (as[j]?).map Backend.Alloy.Signature.parent = (bs[j]?).map Backend.Alloy.Signature.parent) →
        ((as.zipIdx off).filter fun (sig, _) => sig.parent.isNone).map Prod.snd =
        ((bs.zipIdx off).filter fun (sig, _) => sig.parent.isNone).map Prod.snd := by
      intro n
      induction n with
      | zero =>
        intro as bs off ha hb _
        rw [List.eq_nil_of_length_eq_zero ha, List.eq_nil_of_length_eq_zero hb]
      | succ m ih =>
        intro as bs off ha hb hpar
        cases as with
        | nil => simp at ha
        | cons a as' =>
          cases bs with
          | nil => simp at hb
          | cons b bs' =>
            have h0 := hpar 0 (Nat.zero_lt_succ m)
            simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at h0
            simp only [List.zipIdx_cons, List.filter_cons, h0]
            have htail := ih as' bs' (off + 1) (by simpa using ha) (by simpa using hb)
              (fun j hj => hpar (j + 1) (Nat.succ_lt_succ hj))
            split <;> simp [htail]
    exact hgen base.declarations.signatures.length
      (ext.declarations.signatures.take base.declarations.signatures.length)
      base.declarations.signatures 0 hlenTake rfl (fun j hj => by
        rw [List.getElem?_take_of_lt hj]
        exact hext.base_sig_parent j hj)
  conv_lhs => rw [htake]
  rw [List.zipIdx_append, hlenTake, Nat.zero_add, List.filter_append, hdrop, List.append_nil, htakeEq]

theorem state_universe_eq_of_extended (base ext : Schema)
    (hext : ExtendedSchema base ext) (w : Nat) (st st' : State)
    (hsigs : ∀ i < base.declarations.signatures.length, st'.signatures[i]? = st.signatures[i]?) :
    st'.universe ext w = st.universe base w := by
  unfold State.universe
  congr 1
  congr 1
  have hids := zipIdx_filter_parent_none_eq base ext hext
  have hflat : ∀ (xs : List (Backend.Alloy.Signature × Nat)) (s : State),
      (xs.flatMap fun (_, id) => (s.signatures[id]?.getD []).map Atom.object) =
      ((xs.map Prod.snd).flatMap fun id => (s.signatures[id]?.getD []).map Atom.object) := by
    intro xs s
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [hflat, hflat, hids]
  have hmem : ∀ id ∈ (base.declarations.signatures.zipIdx.filter
      fun (sig, _) => sig.parent.isNone).map Prod.snd,
      id < base.declarations.signatures.length := by
    intro id hid
    obtain ⟨⟨sig, idx⟩, hmem, rfl⟩ := List.mem_map.mp hid
    have hzip := (List.mem_filter.mp hmem).1
    have hget := List.mem_zipIdx hzip
    omega
  clear hids hflat
  generalize (base.declarations.signatures.zipIdx.filter
      fun (sig, _) => sig.parent.isNone).map Prod.snd = ids at hmem ⊢
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    simp only [List.flatMap_cons]
    rw [hsigs id (hmem id List.mem_cons_self),
      ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))]

/-- State-by-state agreement on the base signature prefix, fields, and values. -/
def TraceBaseAgrees (n : Nat) (τBase τExt : Trace) : Prop :=
  ∀ t, (∀ i < n, (τExt.state t).signatures[i]? = (τBase.state t).signatures[i]?) ∧
    (τExt.state t).fields = (τBase.state t).fields ∧
    (τExt.state t).values = (τBase.state t).values

theorem eraseSymmetrySlots_baseAgrees (k : Nat) (l : Lasso) :
    TraceBaseAgrees (k + 1) (eraseSymmetrySlots k l).unfold l.unfold := by
  intro t
  have hidx : (eraseSymmetrySlots k l).index t = l.index t := by
    simp [Lasso.index, eraseSymmetrySlots]
  have hlt : l.index t < l.frames.length := l.index_lt t
  have hst : (eraseSymmetrySlots k l).unfold.state t =
      { (l.unfold.state t) with signatures := (l.unfold.state t).signatures.take (k + 1) } := by
    change (eraseSymmetrySlots k l).frames[(eraseSymmetrySlots k l).index t]?.getD _ = _
    rw [hidx]
    simp only [eraseSymmetrySlots, List.getElem?_map]
    cases h : l.frames[l.index t]? with
    | none =>
      have : l.index t ≥ l.frames.length := List.getElem?_eq_none_iff.mp h
      omega
    | some fr =>
      change { fr with signatures := fr.signatures.take (k + 1) } = _
      simp [Lasso.unfold, h]
  rw [hst]
  refine ⟨fun i hi => ?_, rfl, rfl⟩
  simp [List.getElem?_take_of_lt hi]

private def relTypeAlgebra (s : Schema) (depth letDepth : Nat) : RelAlgebra (Option Backend.Alloy.Arity) where
  empty := some
  sig := fun i => if i < s.declarations.signatures.length then some .unary else none
  field := fun i => if i < s.declarations.fields.length then some .binary else none
  var := fun i => if i < depth then some .unary else none
  letVar := fun i => if i < letDepth then some .unary else none
  univ := some .unary
  iden := some .binary
  ints := some .unary
  integer := fun _ => some .unary
  values := fun i => if (s.declarations.signatures[i]?).any Backend.Alloy.Signature.scalar then some .binary else none
  union := Backend.Alloy.sameArity
  inter := Backend.Alloy.sameArity
  diff := Backend.Alloy.sameArity
  product := fun a b => if a == some .unary && b == some .unary then some .binary else none
  join := fun a b => match a, b with
    | some .unary, some .binary | some .binary, some .unary => some .unary
    | some .binary, some .binary => some .binary
    | _, _ => none
  transpose := fun a => if a == some .binary then some .binary else none
  prime := id

private theorem sameArity_isSome {a b : Option Backend.Alloy.Arity}
    (h : (Backend.Alloy.sameArity a b).isSome = true) :
    a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp [Backend.Alloy.sameArity] at h ⊢

theorem rel_eval_eq_of_extended (base ext : Schema)
    (hext : ExtendedSchema base ext) (w : Nat) (τBase τExt : Trace)
    (hag : TraceBaseAgrees base.declarations.signatures.length τBase τExt)
    (depth letDepth : Nat) (r : Rel) (ht : (r.typeOf base depth letDepth).isSome = true)
    (env : Environment) (t : Nat) (letsB letsE : LetEnv)
    (hlets : ∀ j < letDepth, letsE[j]? = letsB[j]?) :
    r.eval ext w τExt env t letsE = r.eval base w τBase env t letsB := by
  let Inv : Option (List (Option Backend.Alloy.Arity)) → Option (List RelMeaning) → Option (List RelMeaning) → Prop :=
    fun tS bS eS =>
      match tS, bS, eS with
      | some ts, some bs, some es =>
        ∃ (hb : bs.length = ts.length) (he : es.length = ts.length),
        ∀ idx (h : idx < ts.length), (ts[idx]).isSome = true →
          ∀ env' t' lB lE, (∀ j < letDepth, lE[j]? = lB[j]?) →
            (es[idx]) env' lE t' = (bs[idx]) env' lB t'
      | none, _, _ => True
      | _, _, _ => False
  have hstep : ∀ op tS bS eS, Inv tS bS eS →
      Inv ((relTypeAlgebra base depth letDepth).step tS op)
        ((relationAlgebra base w τBase).step bS op)
        ((relationAlgebra ext w τExt).step eS op) := by
    intro op tS bS eS hinv
    cases tS with
    | none =>
      cases op <;> simp [RelAlgebra.step, Inv]
    | some ts =>
      cases bS with
      | none => exact False.elim hinv
      | some bs =>
        cases eS with
        | none => exact False.elim hinv
        | some es =>
          obtain ⟨hbLen, heLen, hmatch⟩ := hinv
          have hcons (aT : Option Backend.Alloy.Arity) (fB fE : RelMeaning)
              (hhead : aT.isSome = true → ∀ env' t' lB lE,
                (∀ j < letDepth, lE[j]? = lB[j]?) → fE env' lE t' = fB env' lB t') :
              Inv (some (aT :: ts)) (some (fB :: bs)) (some (fE :: es)) := by
            refine ⟨by simp [hbLen], by simp [heLen], ?_⟩
            intro idx hidx hsome env' t' lB lE hl
            cases idx with
            | zero => exact hhead hsome env' t' lB lE hl
            | succ j => exact hmatch j (Nat.lt_of_succ_lt_succ hidx) hsome env' t' lB lE hl
          cases op with
          | empty ar => exact hcons _ _ _ (fun _ _ _ _ _ _ => rfl)
          | sig i =>
            exact hcons _ _ _ (fun hs _ t' _ _ _ => by
              simp only [relTypeAlgebra, Option.isSome_ite] at hs
              simp only [relationAlgebra, (hag t').1 i hs])
          | field i =>
            exact hcons _ _ _ (fun _ _ t' _ _ _ => by
              simp only [relationAlgebra, (hag t').2.1])
          | var i => exact hcons _ _ _ (fun _ _ _ _ _ _ => rfl)
          | letVar i =>
            exact hcons _ _ _ (fun hs _ _ lB lE hl => by
              simp only [relTypeAlgebra, Option.isSome_ite] at hs
              simp only [relationAlgebra, hl i hs])
          | univ =>
            exact hcons _ _ _ (fun _ _ t' _ _ _ => by
              simp only [relationAlgebra, state_universe_eq_of_extended base ext hext w _ _ (hag t').1])
          | iden =>
            exact hcons _ _ _ (fun _ _ t' _ _ _ => by
              simp only [relationAlgebra, state_universe_eq_of_extended base ext hext w _ _ (hag t').1])
          | ints => exact hcons _ _ _ (fun _ _ _ _ _ _ => rfl)
          | integer n => exact hcons _ _ _ (fun _ _ _ _ _ _ => rfl)
          | values i =>
            exact hcons _ _ _ (fun _ _ t' _ _ _ => by
              simp only [relationAlgebra, (hag t').2.2])
          | union =>
            cases ts with
            | nil => simp [RelAlgebra.step, Inv]
            | cons y ts1 =>
              cases ts1 with
              | nil => simp [RelAlgebra.step, Inv]
              | cons x ts2 =>
                cases bs with | nil => simp at hbLen | cons bY bs1 =>
                cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
                cases es with | nil => simp at heLen | cons eY es1 =>
                cases es1 with | nil => simp at heLen | cons eX es2 =>
                simp only [RelAlgebra.step]
                refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
                intro idx hidx hsome env' t' lB lE hl
                cases idx with
                | zero =>
                  have ⟨hx, hy⟩ := sameArity_isSome hsome
                  have h1 := hmatch 1 (by simp) hx env' t' lB lE hl
                  have h0 := hmatch 0 (by simp) hy env' t' lB lE hl
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h0 ⊢
                  simp only [relationAlgebra, h1, h0]
                | succ j =>
                  exact hmatch (j + 2) (by simp at hidx ⊢; omega) hsome env' t' lB lE hl
          | inter =>
            cases ts with
            | nil => simp [RelAlgebra.step, Inv]
            | cons y ts1 =>
              cases ts1 with
              | nil => simp [RelAlgebra.step, Inv]
              | cons x ts2 =>
                cases bs with | nil => simp at hbLen | cons bY bs1 =>
                cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
                cases es with | nil => simp at heLen | cons eY es1 =>
                cases es1 with | nil => simp at heLen | cons eX es2 =>
                simp only [RelAlgebra.step]
                refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
                intro idx hidx hsome env' t' lB lE hl
                cases idx with
                | zero =>
                  have ⟨hx, hy⟩ := sameArity_isSome hsome
                  have h1 := hmatch 1 (by simp) hx env' t' lB lE hl
                  have h0 := hmatch 0 (by simp) hy env' t' lB lE hl
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h0 ⊢
                  simp only [relationAlgebra, h1, h0]
                | succ j =>
                  exact hmatch (j + 2) (by simp at hidx ⊢; omega) hsome env' t' lB lE hl
          | diff =>
            cases ts with
            | nil => simp [RelAlgebra.step, Inv]
            | cons y ts1 =>
              cases ts1 with
              | nil => simp [RelAlgebra.step, Inv]
              | cons x ts2 =>
                cases bs with | nil => simp at hbLen | cons bY bs1 =>
                cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
                cases es with | nil => simp at heLen | cons eY es1 =>
                cases es1 with | nil => simp at heLen | cons eX es2 =>
                simp only [RelAlgebra.step]
                refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
                intro idx hidx hsome env' t' lB lE hl
                cases idx with
                | zero =>
                  have ⟨hx, hy⟩ := sameArity_isSome hsome
                  have h1 := hmatch 1 (by simp) hx env' t' lB lE hl
                  have h0 := hmatch 0 (by simp) hy env' t' lB lE hl
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h0 ⊢
                  simp only [relationAlgebra, h1, h0]
                | succ j =>
                  exact hmatch (j + 2) (by simp at hidx ⊢; omega) hsome env' t' lB lE hl
          | product =>
            cases ts with
            | nil => simp [RelAlgebra.step, Inv]
            | cons y ts1 =>
              cases ts1 with
              | nil => simp [RelAlgebra.step, Inv]
              | cons x ts2 =>
                cases bs with | nil => simp at hbLen | cons bY bs1 =>
                cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
                cases es with | nil => simp at heLen | cons eY es1 =>
                cases es1 with | nil => simp at heLen | cons eX es2 =>
                simp only [RelAlgebra.step]
                refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
                intro idx hidx hsome env' t' lB lE hl
                cases idx with
                | zero =>
                  have ⟨hx, hy⟩ : x.isSome = true ∧ y.isSome = true := by
                    cases x <;> cases y <;> simp [relTypeAlgebra] at hsome ⊢
                  have h1 := hmatch 1 (by simp) hx env' t' lB lE hl
                  have h0 := hmatch 0 (by simp) hy env' t' lB lE hl
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h0 ⊢
                  simp only [relationAlgebra, h1, h0]
                | succ j =>
                  exact hmatch (j + 2) (by simp at hidx ⊢; omega) hsome env' t' lB lE hl
          | join =>
            cases ts with
            | nil => simp [RelAlgebra.step, Inv]
            | cons y ts1 =>
              cases ts1 with
              | nil => simp [RelAlgebra.step, Inv]
              | cons x ts2 =>
                cases bs with | nil => simp at hbLen | cons bY bs1 =>
                cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
                cases es with | nil => simp at heLen | cons eY es1 =>
                cases es1 with | nil => simp at heLen | cons eX es2 =>
                simp only [RelAlgebra.step]
                refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
                intro idx hidx hsome env' t' lB lE hl
                cases idx with
                | zero =>
                  have ⟨hx, hy⟩ : x.isSome = true ∧ y.isSome = true := by
                    cases x <;> cases y <;> simp [relTypeAlgebra] at hsome ⊢
                  have h1 := hmatch 1 (by simp) hx env' t' lB lE hl
                  have h0 := hmatch 0 (by simp) hy env' t' lB lE hl
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h0 ⊢
                  simp only [relationAlgebra, h1, h0]
                | succ j =>
                  exact hmatch (j + 2) (by simp at hidx ⊢; omega) hsome env' t' lB lE hl
          | transpose =>
            cases ts with
            | nil => simp [RelAlgebra.step, Inv]
            | cons x ts1 =>
              cases bs with | nil => simp at hbLen | cons bX bs1 =>
              cases es with | nil => simp at heLen | cons eX es1 =>
              simp only [RelAlgebra.step]
              refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
              intro idx hidx hsome env' t' lB lE hl
              cases idx with
              | zero =>
                have hx : x.isSome = true := by
                  cases x <;> simp [relTypeAlgebra] at hsome ⊢
                have h0 := hmatch 0 (by simp) hx env' t' lB lE hl
                simp only [List.getElem_cons_zero] at h0 ⊢
                simp only [relationAlgebra, h0]
              | succ j =>
                exact hmatch (j + 1) (by simp at hidx ⊢; omega) hsome env' t' lB lE hl
          | prime =>
            cases ts with
            | nil => simp [RelAlgebra.step, Inv]
            | cons x ts1 =>
              cases bs with | nil => simp at hbLen | cons bX bs1 =>
              cases es with | nil => simp at heLen | cons eX es1 =>
              simp only [RelAlgebra.step]
              refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
              intro idx hidx hsome env' t' lB lE hl
              cases idx with
              | zero =>
                exact hmatch 0 (by simp) hsome env' (t' + 1) lB lE hl
              | succ j =>
                exact hmatch (j + 1) (by simp at hidx ⊢; omega) hsome env' t' lB lE hl
  have hfold : ∀ (ops : List RelOp) tS bS eS, Inv tS bS eS →
      Inv (ops.foldl (relTypeAlgebra base depth letDepth).step tS)
        (ops.foldl (relationAlgebra base w τBase).step bS)
        (ops.foldl (relationAlgebra ext w τExt).step eS) := by
    intro ops
    induction ops with
    | nil => intro _ _ _ h; exact h
    | cons op ops ih =>
      intro tS bS eS h
      exact ih _ _ _ (hstep op tS bS eS h)
  have hfin := hfold r.code (some []) (some []) (some []) ⟨rfl, rfl, fun _ h => by simp at h⟩
  have htEq : r.typeOf base depth letDepth = r.fold (relTypeAlgebra base depth letDepth) none := by
    unfold Rel.typeOf
    congr 1
  rw [htEq] at ht
  unfold Rel.fold at ht
  cases hT : r.code.foldl (relTypeAlgebra base depth letDepth).step (some []) with
  | none => simp [hT] at ht
  | some ts =>
    rw [hT] at ht hfin
    cases ts with
    | nil => simp at ht
    | cons a rest =>
      cases rest with
      | cons _ _ => simp at ht
      | nil =>
        cases hB : r.code.foldl (relationAlgebra base w τBase).step (some []) with
        | none => rw [hB] at hfin; exact False.elim hfin
        | some bs =>
          cases hE : r.code.foldl (relationAlgebra ext w τExt).step (some []) with
          | none => rw [hB, hE] at hfin; exact False.elim hfin
          | some es =>
            rw [hB, hE] at hfin
            obtain ⟨hbLen, heLen, hmatch⟩ := hfin
            cases bs with | nil => simp at hbLen | cons b0 bs' =>
            cases bs' with | cons _ _ => simp at hbLen | nil =>
            cases es with | nil => simp at heLen | cons e0 es' =>
            cases es' with | cons _ _ => simp at heLen | nil =>
            simp only [Rel.eval, Rel.fold, hE, hB]
            exact hmatch 0 (by simp) ht env t letsB letsE hlets

private theorem integer_eval_eq_of_extended (base ext : Schema)
    (hext : ExtendedSchema base ext) (w : Nat) (τBase τExt : Trace)
    (hag : TraceBaseAgrees base.declarations.signatures.length τBase τExt)
    (depth letDepth : Nat) (n : Integer) (ht : n.wellTyped base depth letDepth = true)
    (env : Environment) (t : Nat) (letsB letsE : LetEnv)
    (hlets : ∀ j < letDepth, letsE[j]? = letsB[j]?) :
    n.eval ext w τExt env t letsE = n.eval base w τBase env t letsB := by
  let tAlg : IntegerAlgebra Bool := {
    literal := fun _ => true, count := fun r => (r.typeOf base depth letDepth).isSome
    scalar := fun lo hi r => lo ≤ hi && r.typeOf base depth letDepth == some .unary
    add := (· && ·), subtract := (· && ·), multiply := (· && ·)
    divide := (· && ·), remainder := (· && ·) }
  let eAlg (s : Schema) (τ : Trace) (l : LetEnv) : IntegerAlgebra (Option Int) := {
    literal := Backend.Alloy.boundedInt w
    scalar := fun lo hi r => Backend.Alloy.boundedInt w (scalarValue lo hi (r.eval s w τ env t l))
    count := fun r => Backend.Alloy.boundedInt w (Int.ofNat (r.eval s w τ env t l).eraseDups.length)
    add := fun a b => do Backend.Alloy.boundedInt w ((← a) + (← b))
    subtract := fun a b => do Backend.Alloy.boundedInt w ((← a) - (← b))
    multiply := fun a b => do Backend.Alloy.boundedInt w ((← a) * (← b))
    divide := fun a b => do
      let x ← a; let y ← b
      if y = 0 then none else Backend.Alloy.boundedInt w (x.tdiv y)
    remainder := fun a b => do
      let x ← a; let y ← b
      if y = 0 then none else Backend.Alloy.boundedInt w (x.tmod y) }
  let Inv : Option (List Bool) → Option (List (Option Int)) → Option (List (Option Int)) → Prop :=
    fun tS bS eS =>
      match tS, bS, eS with
      | some ts, some bs, some es =>
        ∃ (hb : bs.length = ts.length) (he : es.length = ts.length),
        ∀ idx (h : idx < ts.length), ts[idx] = true →
          es[idx] = bs[idx]
      | none, _, _ => True
      | _, _, _ => False
  have hstep : ∀ op tS bS eS, Inv tS bS eS →
      Inv (tAlg.step tS op)
        ((eAlg base τBase letsB).step bS op)
        ((eAlg ext τExt letsE).step eS op) := by
    intro op tS bS eS hinv
    cases tS with
    | none => cases op <;> simp [IntegerAlgebra.step, Inv]
    | some ts =>
      cases bS with | none => exact False.elim hinv | some bs =>
      cases eS with | none => exact False.elim hinv | some es =>
      obtain ⟨hbLen, heLen, hmatch⟩ := hinv
      have hcons (aT : Bool) (vB vE : Option Int) (hh : aT = true → vE = vB) :
          Inv (some (aT :: ts)) (some (vB :: bs)) (some (vE :: es)) := by
        refine ⟨by simp [hbLen], by simp [heLen], ?_⟩
        intro idx hidx htrue
        cases idx with
        | zero => exact hh htrue
        | succ j => exact hmatch j (Nat.lt_of_succ_lt_succ hidx) htrue
      have hbin (f : Option Int → Option Int → Option Int) :
          match ts, bs, es with
          | y :: x :: ts', bY :: bX :: bs', eY :: eX :: es' =>
            Inv (some ((x && y) :: ts')) (some (f bX bY :: bs')) (some (f eX eY :: es'))
          | _, _, _ => True := by
        cases ts with
        | nil => trivial
        | cons y ts1 =>
          cases ts1 with
          | nil => trivial
          | cons x ts2 =>
            cases bs with | nil => simp at hbLen | cons bY bs1 =>
            cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
            cases es with | nil => simp at heLen | cons eY es1 =>
            cases es1 with | nil => simp at heLen | cons eX es2 =>
            refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
            intro idx hidx htrue
            cases idx with
            | zero =>
              simp only [List.getElem_cons_zero, Bool.and_eq_true] at htrue
              have h1 := hmatch 1 (by simp) htrue.1
              have h0 := hmatch 0 (by simp) htrue.2
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h0 ⊢
              rw [h1, h0]
            | succ j =>
              exact hmatch (j + 2) (by simp at hidx ⊢; omega) htrue
      cases op with
      | literal k => exact hcons _ _ _ (fun _ => rfl)
      | count r =>
        exact hcons _ _ _ (fun hr => by
          dsimp only [eAlg]
          rw [rel_eval_eq_of_extended base ext hext w τBase τExt hag depth letDepth r hr env t letsB letsE hlets])
      | scalar lo hi r =>
        exact hcons _ _ _ (fun hr => by
          dsimp only [tAlg] at hr
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          have hrs : (r.typeOf base depth letDepth).isSome = true := by rw [hr.2]; rfl
          dsimp only [eAlg]
          rw [rel_eval_eq_of_extended base ext hext w τBase τExt hag depth letDepth r hrs env t letsB letsE hlets])
      | add =>
        cases ts with
        | nil => simp [IntegerAlgebra.step, Inv]
        | cons y ts1 => cases ts1 with
          | nil => simp [IntegerAlgebra.step, Inv]
          | cons x ts2 =>
            cases bs with | nil => simp at hbLen | cons bY bs1 =>
            cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
            cases es with | nil => simp at heLen | cons eY es1 =>
            cases es1 with | nil => simp at heLen | cons eX es2 =>
            exact hbin (eAlg base τBase letsB).add
      | subtract =>
        cases ts with
        | nil => simp [IntegerAlgebra.step, Inv]
        | cons y ts1 => cases ts1 with
          | nil => simp [IntegerAlgebra.step, Inv]
          | cons x ts2 =>
            cases bs with | nil => simp at hbLen | cons bY bs1 =>
            cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
            cases es with | nil => simp at heLen | cons eY es1 =>
            cases es1 with | nil => simp at heLen | cons eX es2 =>
            exact hbin (eAlg base τBase letsB).subtract
      | multiply =>
        cases ts with
        | nil => simp [IntegerAlgebra.step, Inv]
        | cons y ts1 => cases ts1 with
          | nil => simp [IntegerAlgebra.step, Inv]
          | cons x ts2 =>
            cases bs with | nil => simp at hbLen | cons bY bs1 =>
            cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
            cases es with | nil => simp at heLen | cons eY es1 =>
            cases es1 with | nil => simp at heLen | cons eX es2 =>
            exact hbin (eAlg base τBase letsB).multiply
      | divide =>
        cases ts with
        | nil => simp [IntegerAlgebra.step, Inv]
        | cons y ts1 => cases ts1 with
          | nil => simp [IntegerAlgebra.step, Inv]
          | cons x ts2 =>
            cases bs with | nil => simp at hbLen | cons bY bs1 =>
            cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
            cases es with | nil => simp at heLen | cons eY es1 =>
            cases es1 with | nil => simp at heLen | cons eX es2 =>
            exact hbin (eAlg base τBase letsB).divide
      | remainder =>
        cases ts with
        | nil => simp [IntegerAlgebra.step, Inv]
        | cons y ts1 => cases ts1 with
          | nil => simp [IntegerAlgebra.step, Inv]
          | cons x ts2 =>
            cases bs with | nil => simp at hbLen | cons bY bs1 =>
            cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
            cases es with | nil => simp at heLen | cons eY es1 =>
            cases es1 with | nil => simp at heLen | cons eX es2 =>
            exact hbin (eAlg base τBase letsB).remainder
  have hfold : ∀ (ops : List IntegerOp) tS bS eS, Inv tS bS eS →
      Inv (ops.foldl tAlg.step tS)
        (ops.foldl (eAlg base τBase letsB).step bS)
        (ops.foldl (eAlg ext τExt letsE).step eS) := by
    intro ops
    induction ops with
    | nil => intro _ _ _ h; exact h
    | cons op ops ih => intro tS bS eS h; exact ih _ _ _ (hstep op tS bS eS h)
  have hfin := hfold n.code (some []) (some []) (some []) ⟨rfl, rfl, fun _ h => by simp at h⟩
  have htEq : n.wellTyped base depth letDepth = n.fold tAlg false := by
    unfold Integer.wellTyped
    congr 1
  rw [htEq] at ht
  unfold Integer.fold at ht
  cases hT : n.code.foldl tAlg.step (some []) with
  | none => simp [hT] at ht
  | some ts =>
    rw [hT] at ht hfin
    cases ts with
    | nil => simp at ht
    | cons a rest =>
      cases rest with
      | cons _ _ => simp at ht
      | nil =>
        cases hB : n.code.foldl (eAlg base τBase letsB).step (some []) with
        | none => rw [hB] at hfin; exact False.elim hfin
        | some bs =>
          cases hE : n.code.foldl (eAlg ext τExt letsE).step (some []) with
          | none => rw [hB, hE] at hfin; exact False.elim hfin
          | some es =>
            rw [hB, hE] at hfin
            obtain ⟨hbLen, heLen, hmatch⟩ := hfin
            cases bs with | nil => simp at hbLen | cons b0 bs' =>
            cases bs' with | cons _ _ => simp at hbLen | nil =>
            cases es with | nil => simp at heLen | cons e0 es' =>
            cases es' with | cons _ _ => simp at heLen | nil =>
            have heEval : ∀ s τ l, n.eval s w τ env t l = n.fold (eAlg s τ l) none := by
              intro s τ l; unfold Integer.eval; congr 1
            rw [heEval ext τExt letsE, heEval base τBase letsB]
            simp only [Integer.fold, hE, hB]
            exact hmatch 0 (by simp) ht

private def formulaTypeAlgebra (s : Schema) : FormulaAlgebra (Nat × Nat → Bool) where
  truth := fun _ => true
  falsity := fun _ => true
  equal := fun a b (d, ld) => (Backend.Alloy.sameArity (a.typeOf s d ld) (b.typeOf s d ld)).isSome
  subset := fun a b (d, ld) => (Backend.Alloy.sameArity (a.typeOf s d ld) (b.typeOf s d ld)).isSome
  mult := fun _ r (d, ld) => (r.typeOf s d ld).isSome
  compare := fun _ a b (d, ld) => a.wellTyped s d ld && b.wellTyped s d ld
  unary := fun _ p dl => p dl
  binary := fun _ p q dl => p dl && q dl
  all := fun r p (d, ld) => r.typeOf s d ld == some .unary && p (d + 1, ld)
  exists_ := fun r p (d, ld) => r.typeOf s d ld == some .unary && p (d + 1, ld)
  let_ := fun r p (d, ld) => r.typeOf s d ld == some .unary && p (d, ld + 1)

theorem formula_holds_defined_iff_of_extended (base ext : Schema)
    (hext : ExtendedSchema base ext) (w : Nat) (τBase τExt : Trace)
    (hag : TraceBaseAgrees base.declarations.signatures.length τBase τExt)
    (p : Formula) (depth letDepth : Nat) (ht : p.wellTyped base depth letDepth = true)
    (env : Environment) (t : Nat) (letsB letsE : LetEnv)
    (hlets : ∀ j < letDepth, letsE[j]? = letsB[j]?) :
    (p.Holds ext w τExt env t letsE ↔ p.Holds base w τBase env t letsB) ∧
    (p.Defined ext w τExt env t letsE ↔ p.Defined base w τBase env t letsB) := by
  let Inv (algB algE : FormulaAlgebra FormulaMeaning)
      (tS : Option (List (Nat × Nat → Bool)))
      (bS eS : Option (List FormulaMeaning)) : Prop :=
    match tS, bS, eS with
    | some ts, some bs, some es =>
      ∃ (hb : bs.length = ts.length) (he : es.length = ts.length),
      ∀ idx (h : idx < ts.length) (d ld : Nat), ts[idx] (d, ld) = true →
        ∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) →
          ((es[idx]) env' lE t' ↔ (bs[idx]) env' lB t')
    | none, _, _ => True
    | _, _, _ => False
  have run (algB algE : FormulaAlgebra FormulaMeaning)
      (hSame :
        (∀ env' t' lB lE, algE.truth env' lE t' ↔ algB.truth env' lB t') ∧
        (∀ env' t' lB lE, algE.falsity env' lE t' ↔ algB.falsity env' lB t') ∧
        (∀ a b d ld, (Backend.Alloy.sameArity (a.typeOf base d ld) (b.typeOf base d ld)).isSome = true →
          ∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) →
            (algE.equal a b env' lE t' ↔ algB.equal a b env' lB t') ∧
            (algE.subset a b env' lE t' ↔ algB.subset a b env' lB t')) ∧
        (∀ m r d ld, (r.typeOf base d ld).isSome = true →
          ∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) →
            (algE.mult m r env' lE t' ↔ algB.mult m r env' lB t')) ∧
        (∀ op a b d ld, a.wellTyped base d ld = true → b.wellTyped base d ld = true →
          ∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) →
            (algE.compare op a b env' lE t' ↔ algB.compare op a b env' lB t')) ∧
        (∀ op (pB pE : FormulaMeaning) (d ld : Nat),
          (∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) → (pE env' lE t' ↔ pB env' lB t')) →
          ∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) →
            (algE.unary op pE env' lE t' ↔ algB.unary op pB env' lB t')) ∧
        (∀ op (pB pE qB qE : FormulaMeaning) (d ld : Nat),
          (∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) → (pE env' lE t' ↔ pB env' lB t')) →
          (∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) → (qE env' lE t' ↔ qB env' lB t')) →
          ∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) →
            (algE.binary op pE qE env' lE t' ↔ algB.binary op pB qB env' lB t')) ∧
        (∀ r (pB pE : FormulaMeaning) (d ld : Nat),
          r.typeOf base d ld = some .unary →
          (∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) → (pE env' lE t' ↔ pB env' lB t')) →
          ∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) →
            (algE.all r pE env' lE t' ↔ algB.all r pB env' lB t') ∧
            (algE.exists_ r pE env' lE t' ↔ algB.exists_ r pB env' lB t')) ∧
        (∀ r (pB pE : FormulaMeaning) (d ld : Nat),
          r.typeOf base d ld = some .unary →
          (∀ env' t' lB lE, (∀ j < ld + 1, lE[j]? = lB[j]?) → (pE env' lE t' ↔ pB env' lB t')) →
          ∀ env' t' lB lE, (∀ j < ld, lE[j]? = lB[j]?) →
            (algE.let_ r pE env' lE t' ↔ algB.let_ r pB env' lB t'))) :
      p.fold algE (fun _ _ _ => False) env letsE t ↔
      p.fold algB (fun _ _ _ => False) env letsB t := by
    obtain ⟨hT0, hF0, hEqSub, hMult, hCmp, hUn, hBin, hQuant, hLet⟩ := hSame
    have hstep : ∀ op tS bS eS, Inv algB algE tS bS eS →
        Inv algB algE ((formulaTypeAlgebra base).step tS op) (algB.step bS op) (algE.step eS op) := by
      intro op tS bS eS hinv
      cases tS with
      | none => cases op <;> simp [FormulaAlgebra.step, Inv]
      | some ts =>
        cases bS with | none => exact False.elim hinv | some bs =>
        cases eS with | none => exact False.elim hinv | some es =>
        obtain ⟨hbLen, heLen, hmatch⟩ := hinv
        have hcons (aT : Nat × Nat → Bool) (fB fE : FormulaMeaning)
            (hh : ∀ d ld, aT (d, ld) = true → ∀ env' t' lB lE,
              (∀ j < ld, lE[j]? = lB[j]?) → (fE env' lE t' ↔ fB env' lB t')) :
            Inv algB algE (some (aT :: ts)) (some (fB :: bs)) (some (fE :: es)) := by
          refine ⟨by simp [hbLen], by simp [heLen], ?_⟩
          intro idx hidx d ld htrue env' t' lB lE hl
          cases idx with
          | zero => exact hh d ld htrue env' t' lB lE hl
          | succ j => exact hmatch j (Nat.lt_of_succ_lt_succ hidx) d ld htrue env' t' lB lE hl
        cases op with
        | truth => exact hcons _ _ _ (fun _ _ _ env' t' lB lE _ => hT0 env' t' lB lE)
        | falsity => exact hcons _ _ _ (fun _ _ _ env' t' lB lE _ => hF0 env' t' lB lE)
        | equal a b => exact hcons _ _ _ (fun d ld ht env' t' lB lE hl => (hEqSub a b d ld ht env' t' lB lE hl).1)
        | subset a b => exact hcons _ _ _ (fun d ld ht env' t' lB lE hl => (hEqSub a b d ld ht env' t' lB lE hl).2)
        | mult m r => exact hcons _ _ _ (fun d ld ht env' t' lB lE hl => hMult m r d ld ht env' t' lB lE hl)
        | compare op a b =>
          exact hcons _ _ _ (fun d ld ht env' t' lB lE hl => by
            simp only [formulaTypeAlgebra, Bool.and_eq_true] at ht
            exact hCmp op a b d ld ht.1 ht.2 env' t' lB lE hl)
        | unary op =>
          cases ts with | nil => simp [FormulaAlgebra.step, Inv] | cons x ts1 =>
          cases bs with | nil => simp at hbLen | cons bX bs1 =>
          cases es with | nil => simp at heLen | cons eX es1 =>
          simp only [FormulaAlgebra.step]
          refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
          intro idx hidx d ld htrue env' t' lB lE hl
          cases idx with
          | zero => exact hUn op bX eX d ld (hmatch 0 (by simp) d ld htrue) env' t' lB lE hl
          | succ j => exact hmatch (j + 1) (by simp at hidx ⊢; omega) d ld htrue env' t' lB lE hl
        | binary op =>
          cases ts with | nil => simp [FormulaAlgebra.step, Inv] | cons y ts1 =>
          cases ts1 with | nil => simp [FormulaAlgebra.step, Inv] | cons x ts2 =>
          cases bs with | nil => simp at hbLen | cons bY bs1 =>
          cases bs1 with | nil => simp at hbLen | cons bX bs2 =>
          cases es with | nil => simp at heLen | cons eY es1 =>
          cases es1 with | nil => simp at heLen | cons eX es2 =>
          simp only [FormulaAlgebra.step]
          refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
          intro idx hidx d ld htrue env' t' lB lE hl
          cases idx with
          | zero =>
            simp only [List.getElem_cons_zero, formulaTypeAlgebra, Bool.and_eq_true] at htrue
            exact hBin op bX eX bY eY d ld
              (hmatch 1 (by simp) d ld htrue.1) (hmatch 0 (by simp) d ld htrue.2) env' t' lB lE hl
          | succ j => exact hmatch (j + 2) (by simp at hidx ⊢; omega) d ld htrue env' t' lB lE hl
        | all r =>
          cases ts with | nil => simp [FormulaAlgebra.step, Inv] | cons x ts1 =>
          cases bs with | nil => simp at hbLen | cons bX bs1 =>
          cases es with | nil => simp at heLen | cons eX es1 =>
          simp only [FormulaAlgebra.step]
          refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
          intro idx hidx d ld htrue env' t' lB lE hl
          cases idx with
          | zero =>
            simp only [List.getElem_cons_zero, formulaTypeAlgebra, Bool.and_eq_true, beq_iff_eq] at htrue
            exact (hQuant r bX eX d ld htrue.1 (hmatch 0 (by simp) (d + 1) ld htrue.2) env' t' lB lE hl).1
          | succ j => exact hmatch (j + 1) (by simp at hidx ⊢; omega) d ld htrue env' t' lB lE hl
        | exists_ r =>
          cases ts with | nil => simp [FormulaAlgebra.step, Inv] | cons x ts1 =>
          cases bs with | nil => simp at hbLen | cons bX bs1 =>
          cases es with | nil => simp at heLen | cons eX es1 =>
          simp only [FormulaAlgebra.step]
          refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
          intro idx hidx d ld htrue env' t' lB lE hl
          cases idx with
          | zero =>
            simp only [List.getElem_cons_zero, formulaTypeAlgebra, Bool.and_eq_true, beq_iff_eq] at htrue
            exact (hQuant r bX eX d ld htrue.1 (hmatch 0 (by simp) (d + 1) ld htrue.2) env' t' lB lE hl).2
          | succ j => exact hmatch (j + 1) (by simp at hidx ⊢; omega) d ld htrue env' t' lB lE hl
        | let_ r =>
          cases ts with | nil => simp [FormulaAlgebra.step, Inv] | cons x ts1 =>
          cases bs with | nil => simp at hbLen | cons bX bs1 =>
          cases es with | nil => simp at heLen | cons eX es1 =>
          simp only [FormulaAlgebra.step]
          refine ⟨by simp at hbLen ⊢; omega, by simp at heLen ⊢; omega, ?_⟩
          intro idx hidx d ld htrue env' t' lB lE hl
          cases idx with
          | zero =>
            simp only [List.getElem_cons_zero, formulaTypeAlgebra, Bool.and_eq_true, beq_iff_eq] at htrue
            exact hLet r bX eX d ld htrue.1 (hmatch 0 (by simp) d (ld + 1) htrue.2) env' t' lB lE hl
          | succ j => exact hmatch (j + 1) (by simp at hidx ⊢; omega) d ld htrue env' t' lB lE hl
    have hfold : ∀ (ops : List FormulaOp) tS bS eS, Inv algB algE tS bS eS →
        Inv algB algE (ops.foldl (formulaTypeAlgebra base).step tS)
          (ops.foldl algB.step bS) (ops.foldl algE.step eS) := by
      intro ops
      induction ops with
      | nil => intro _ _ _ h; exact h
      | cons op ops ih => intro tS bS eS h; exact ih _ _ _ (hstep op tS bS eS h)
    have hfin := hfold p.code (some []) (some []) (some []) ⟨rfl, rfl, fun _ h => by simp at h⟩
    have htEq : p.wellTyped base depth letDepth =
        p.fold (formulaTypeAlgebra base) (fun _ => false) (depth, letDepth) := by
      unfold Formula.wellTyped
      congr 2
    rw [htEq] at ht
    unfold Formula.fold at ht
    cases hT : p.code.foldl (formulaTypeAlgebra base).step (some []) with
    | none => simp [hT] at ht
    | some ts =>
      rw [hT] at ht hfin
      cases ts with
      | nil => simp at ht
      | cons a rest =>
        cases rest with
        | cons _ _ => simp at ht
        | nil =>
          cases hB : p.code.foldl algB.step (some []) with
          | none => rw [hB] at hfin; exact False.elim hfin
          | some bs =>
            cases hE : p.code.foldl algE.step (some []) with
            | none => rw [hB, hE] at hfin; exact False.elim hfin
            | some es =>
              rw [hB, hE] at hfin
              obtain ⟨hbLen, heLen, hmatch⟩ := hfin
              cases bs with | nil => simp at hbLen | cons b0 bs' =>
              cases bs' with | cons _ _ => simp at hbLen | nil =>
              cases es with | nil => simp at heLen | cons e0 es' =>
              cases es' with | cons _ _ => simp at heLen | nil =>
              simp only [Formula.fold, hE, hB]
              exact hmatch 0 (by simp) depth letDepth ht env t letsB letsE hlets
  have hletPush : ∀ (r : Rel) d ld env' (lB lE : LetEnv),
      r.typeOf base d ld = some .unary →
      (∀ j < ld, lE[j]? = lB[j]?) →
      ∀ j < ld + 1,
        ((fun u => r.eval ext w τExt env' u lE) :: lE)[j]? =
        ((fun u => r.eval base w τBase env' u lB) :: lB)[j]? := by
    intro r d ld env' lB lE hr hl j hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq]
      funext u
      exact rel_eval_eq_of_extended base ext hext w τBase τExt hag d ld r (by rw [hr]; rfl) env' u lB lE hl
    | succ j' => exact hl j' (Nat.lt_of_succ_lt_succ hj)
  constructor
  · apply run (formulaAlgebra base w τBase) (formulaAlgebra ext w τExt)
    refine ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b d ld h env' t' lB lE hl
      have ⟨ha, hb⟩ := sameArity_isSome h
      have ea := rel_eval_eq_of_extended base ext hext w τBase τExt hag d ld a ha env' t' lB lE hl
      have eb := rel_eval_eq_of_extended base ext hext w τBase τExt hag d ld b hb env' t' lB lE hl
      simp only [formulaAlgebra, ea, eb, and_self]
    · intro m r d ld hr env' t' lB lE hl
      have er := rel_eval_eq_of_extended base ext hext w τBase τExt hag d ld r hr env' t' lB lE hl
      simp only [formulaAlgebra, er]
    · intro op a b d ld ha hb env' t' lB lE hl
      have ea := integer_eval_eq_of_extended base ext hext w τBase τExt hag d ld a ha env' t' lB lE hl
      have eb := integer_eval_eq_of_extended base ext hext w τBase τExt hag d ld b hb env' t' lB lE hl
      simp only [formulaAlgebra, ea, eb]
    · intro op pB pE d ld hp env' t' lB lE hl
      cases op <;> simp only [formulaAlgebra]
      · exact not_congr (hp env' t' lB lE hl)
      · exact hp env' (t' + 1) lB lE hl
      · exact forall_congr' fun j => imp_congr_right fun _ => hp env' j lB lE hl
      · exact exists_congr fun j => and_congr_right fun _ => hp env' j lB lE hl
      · exact exists_congr fun j => and_congr_right fun _ => hp env' j lB lE hl
      · exact exists_congr fun j => and_congr_right fun _ => hp env' j lB lE hl
      · exact forall_congr' fun j => imp_congr_right fun _ => hp env' j lB lE hl
    · intro op pB pE qB qE d ld hp hq env' t' lB lE hl
      cases op <;> simp only [formulaAlgebra]
      · exact and_congr (hp env' t' lB lE hl) (hq env' t' lB lE hl)
      · exact or_congr (hp env' t' lB lE hl) (hq env' t' lB lE hl)
      · exact imp_congr (hp env' t' lB lE hl) (hq env' t' lB lE hl)
      · exact exists_congr fun j => and_congr_right fun _ =>
          and_congr (hq env' j lB lE hl) (forall_congr' fun k => imp_congr_right fun _ =>
            imp_congr_right fun _ => hp env' k lB lE hl)
      · exact forall_congr' fun j => imp_congr_right fun _ =>
          imp_congr (forall_congr' fun k => imp_congr_right fun _ =>
            imp_congr_right fun _ => not_congr (hp env' k lB lE hl)) (hq env' j lB lE hl)
      · exact exists_congr fun j => and_congr_right fun _ =>
          and_congr (hq env' j lB lE hl) (forall_congr' fun k => imp_congr_right fun _ =>
            imp_congr_right fun _ => hp env' k lB lE hl)
      · exact forall_congr' fun j => imp_congr_right fun _ =>
          imp_congr (forall_congr' fun k => imp_congr_right fun _ =>
            imp_congr_right fun _ => not_congr (hp env' k lB lE hl)) (hq env' j lB lE hl)
    · intro r pB pE d ld hr hp env' t' lB lE hl
      have er := rel_eval_eq_of_extended base ext hext w τBase τExt hag d ld r (by rw [hr]; rfl) env' t' lB lE hl
      simp only [formulaAlgebra, er]
      exact ⟨forall_congr' fun x => imp_congr_right fun _ => hp (x :: env') t' lB lE hl,
        exists_congr fun x => and_congr_right fun _ => hp (x :: env') t' lB lE hl⟩
    · intro r pB pE d ld hr hp env' t' lB lE hl
      exact hp env' t' _ _ (hletPush r d ld env' lB lE hr hl)
  · apply run (definedAlgebra base w τBase) (definedAlgebra ext w τExt)
    refine ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _; exact ⟨Iff.rfl, Iff.rfl⟩
    · intro _ _ _ _ _ _ _ _ _ _; exact Iff.rfl
    · intro op a b d ld ha hb env' t' lB lE hl
      have ea := integer_eval_eq_of_extended base ext hext w τBase τExt hag d ld a ha env' t' lB lE hl
      have eb := integer_eval_eq_of_extended base ext hext w τBase τExt hag d ld b hb env' t' lB lE hl
      simp only [definedAlgebra, ea, eb]
    · intro op pB pE d ld hp env' t' lB lE hl
      cases op <;> simp only [definedAlgebra]
      · exact hp env' t' lB lE hl
      · exact hp env' (t' + 1) lB lE hl
      · exact forall_congr' fun j => imp_congr_right fun _ => hp env' j lB lE hl
      · exact forall_congr' fun j => imp_congr_right fun _ => hp env' j lB lE hl
      · exact forall_congr' fun j => imp_congr_right fun _ => hp env' j lB lE hl
      · exact forall_congr' fun j => imp_congr_right fun _ => hp env' j lB lE hl
      · exact forall_congr' fun j => imp_congr_right fun _ => hp env' j lB lE hl
    · intro op pB pE qB qE d ld hp hq env' t' lB lE hl
      cases op <;> simp only [definedAlgebra]
      · exact and_congr (hp env' t' lB lE hl) (hq env' t' lB lE hl)
      · exact and_congr (hp env' t' lB lE hl) (hq env' t' lB lE hl)
      · exact and_congr (hp env' t' lB lE hl) (hq env' t' lB lE hl)
      · exact forall_congr' fun j => imp_congr_right fun _ =>
          and_congr (hp env' j lB lE hl) (hq env' j lB lE hl)
      · exact forall_congr' fun j => imp_congr_right fun _ =>
          and_congr (hp env' j lB lE hl) (hq env' j lB lE hl)
      · exact forall_congr' fun j => imp_congr_right fun _ =>
          and_congr (hp env' j lB lE hl) (hq env' j lB lE hl)
      · exact forall_congr' fun j => imp_congr_right fun _ =>
          and_congr (hp env' j lB lE hl) (hq env' j lB lE hl)
    · intro r pB pE d ld hr hp env' t' lB lE hl
      have er := rel_eval_eq_of_extended base ext hext w τBase τExt hag d ld r (by rw [hr]; rfl) env' t' lB lE hl
      simp only [definedAlgebra, er]
      exact ⟨forall_congr' fun x => imp_congr_right fun _ => hp (x :: env') t' lB lE hl,
        forall_congr' fun x => imp_congr_right fun _ => hp (x :: env') t' lB lE hl⟩
    · intro r pB pE d ld hr hp env' t' lB lE hl
      exact hp env' t' _ _ (hletPush r d ld env' lB lE hr hl)

/-! ### Projecting target satisfaction back to the base compiled module -/

private theorem state_wellFormed_eraseSymmetrySlots (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k)
    (plan : List (SymmetryEntry k)) (st : State)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (hwf : st.wellFormed (symmetrySchema v table plan caps).declarations = true) :
    ({ st with signatures := st.signatures.take (k + 1) } : State).wellFormed
      (schemaFor v table caps).declarations = true := by
  have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hsymLen : (symmetrySchema v table plan caps).declarations.signatures.length =
      k + 1 + (plan.flatMap entrySignatures).length := by
    simp only [symmetrySchema, schemaFor, schema, List.length_append, List.length_map,
      List.length_zipIdx, List.length_cons, List.length_finRange]
  simp only [Backend.Alloy.Instance.wellFormed, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwf ⊢
  obtain ⟨⟨⟨hsLen, hfLen⟩, hsDup⟩, hfOk⟩ := hwf
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, hfOk⟩
  · rw [List.length_take, hsLen, hsymLen, hbaseLen]
    omega
  · simpa [symmetrySchema] using hfLen
  · intro xs hxs
    exact hsDup xs (List.mem_of_mem_take hxs)

theorem sigDecl_row_iff (sigs : List Backend.Alloy.Signature)
    (atoms : List (List Nat)) (decl : Backend.Alloy.Signature) (id : Nat) :
    (Id.run do
      let extent := atoms[id]?.getD []
      let children := (sigs.zipIdx.filter fun (child, _) => child.parent == some id).map Prod.snd
      let included := decl.parent.all fun parent => extent.all (atoms[parent]?.getD []).contains
      let covered := !decl.isAbstract || children.isEmpty ||
        extent.all (fun atom => children.any fun child => (atoms[child]?.getD []).contains atom)
      let disjoint := sigs.zipIdx.all fun (other, j) =>
        id == j || decl.parent != other.parent ||
        extent.all (fun atom => !(atoms[j]?.getD []).contains atom)
      return included && covered && disjoint && decl.multiplicity.holds extent.length) = true ↔
    (((decl.parent.all fun parent => (atoms[id]?.getD []).all (atoms[parent]?.getD []).contains) = true ∧
      ((!decl.isAbstract ||
        ((sigs.zipIdx.filter fun (child, _) => child.parent == some id).map Prod.snd).isEmpty ||
        (atoms[id]?.getD []).all (fun atom =>
          ((sigs.zipIdx.filter fun (child, _) => child.parent == some id).map Prod.snd).any
            fun child => (atoms[child]?.getD []).contains atom)) = true)) ∧
      (∀ pair ∈ sigs.zipIdx,
        (id == pair.2 || decl.parent != pair.1.parent ||
          (atoms[id]?.getD []).all (fun atom => !(atoms[pair.2]?.getD []).contains atom)) = true)) ∧
      decl.multiplicity.holds (atoms[id]?.getD []).length = true := by
  change ((((decl.parent.all fun parent => (atoms[id]?.getD []).all (atoms[parent]?.getD []).contains) &&
      (!decl.isAbstract ||
        ((sigs.zipIdx.filter fun (child, _) => child.parent == some id).map Prod.snd).isEmpty ||
        (atoms[id]?.getD []).all (fun atom =>
          ((sigs.zipIdx.filter fun (child, _) => child.parent == some id).map Prod.snd).any
            fun child => (atoms[child]?.getD []).contains atom))) &&
      (sigs.zipIdx.all fun (other, j) =>
        id == j || decl.parent != other.parent ||
        (atoms[id]?.getD []).all (fun atom => !(atoms[j]?.getD []).contains atom))) &&
      decl.multiplicity.holds (atoms[id]?.getD []).length) = true ↔ _
  simp only [Bool.and_eq_true, List.all_eq_true]

private theorem state_declarations_eraseSymmetrySlots (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k)
    (plan : List (SymmetryEntry k)) (st : State)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (hdecl : st.declarations (symmetrySchema v table plan caps).declarations = true) :
    ({ st with signatures := st.signatures.take (k + 1) } : State).declarations
      (schemaFor v table caps).declarations = true := by
  have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hext := extendedSchema_symmetrySchema v table plan caps
  simp only [Backend.Alloy.Instance.declarations, Bool.and_eq_true, List.all_eq_true] at hdecl ⊢
  obtain ⟨hsigDecl, hfldDecl⟩ := hdecl
  constructor
  · intro pair hpair
    obtain ⟨decl, id⟩ := pair
    have hlt : id < k + 1 := by
      have hmem := List.mem_zipIdx hpair
      omega
    have hgetBase : (schemaFor v table caps).declarations.signatures[id]? = some decl := by
      have hmem := List.mem_zipIdx hpair
      simp only [Nat.zero_add, Nat.sub_zero] at hmem
      rw [List.getElem?_eq_getElem (by omega), hmem.2.2]
    have hgetExt : ∃ extDecl, (symmetrySchema v table plan caps).declarations.signatures[id]? = some extDecl ∧
        extDecl.parent = decl.parent ∧ extDecl.multiplicity = decl.multiplicity ∧
        (decl.isAbstract = true → extDecl.isAbstract = true) := by
      have hltE : id < (symmetrySchema v table plan caps).declarations.signatures.length := by
        have := hext.sigs_le; omega
      refine ⟨(symmetrySchema v table plan caps).declarations.signatures[id],
        List.getElem?_eq_getElem hltE, ?_, ?_, ?_⟩
      · have hp := hext.base_sig_parent id (by omega)
        rw [List.getElem?_eq_getElem hltE, hgetBase] at hp
        simpa using hp
      · have hm := hext.base_sig_mult id (by omega)
        rw [List.getElem?_eq_getElem hltE, hgetBase] at hm
        simpa using hm
      · intro habs
        have ha := hext.base_sig_abstract id (by omega) (by rw [hgetBase]; simpa using habs)
        rw [List.getElem?_eq_getElem hltE] at ha
        simpa using ha
    obtain ⟨extDecl, hExtGet, hParEq, hMultEq, hAbsImp⟩ := hgetExt
    have hExtMem : (extDecl, id) ∈ (symmetrySchema v table plan caps).declarations.signatures.zipIdx := by
      have hltE : id < (symmetrySchema v table plan caps).declarations.signatures.length := by
        have := hext.sigs_le; omega
      have : (symmetrySchema v table plan caps).declarations.signatures[id] = extDecl := by
        simpa [hltE] using hExtGet
      have hgetZ : (symmetrySchema v table plan caps).declarations.signatures.zipIdx[id]? = some (extDecl, id) := by
        simp [hltE, this]
      exact List.mem_of_getElem? hgetZ
    have hExtRow := hsigDecl (extDecl, id) hExtMem
    rw [sigDecl_row_iff] at hExtRow ⊢
    obtain ⟨⟨⟨hInc, hCov⟩, hDisj⟩, hMult⟩ := hExtRow
    have hInc' : ∀ p, extDecl.parent = some p →
        (st.signatures[id]?.getD []).all (st.signatures[p]?.getD []).contains = true := by
      intro p hp
      rw [hp] at hInc
      simpa using hInc
    have htakeAt : ∀ j < k + 1, (st.signatures.take (k + 1))[j]? = st.signatures[j]? :=
      fun j hj => List.getElem?_take_of_lt hj
    rw [htakeAt id hlt]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Option.all_eq_true]
      intro p hp
      have hplt : p < k + 1 := by
        cases id with
        | zero => simp [schemaFor, schema] at hgetBase; cases hgetBase; cases hp
        | succ m =>
          have hmemTail := List.mem_of_getElem? (by
            simpa only [schemaFor, schema, List.getElem?_cons_succ] using hgetBase)
          obtain ⟨d, _, rfl⟩ := List.mem_map.mp hmemTail
          cases hp; omega
      rw [htakeAt p hplt]
      exact hInc' p (hParEq ▸ hp)
    · -- `covered`: only `id = 0` has `decl.isAbstract = true` in `schemaFor`
      cases habs : decl.isAbstract with
      | false => simp
      | true =>
        have hid0 : id = 0 := by
          cases id with
          | zero => rfl
          | succ m =>
            have hmemTail := List.mem_of_getElem? (by
              simpa only [schemaFor, schema, List.getElem?_cons_succ] using hgetBase)
            obtain ⟨d, _, rfl⟩ := List.mem_map.mp hmemTail
            simp at habs
        subst hid0
        have hextAbs : extDecl.isAbstract = true := hAbsImp habs
        simp only [hextAbs, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hCov
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true]
        rcases hCov with hEmpty | hAtomCov
        · left
          rw [List.isEmpty_iff] at hEmpty ⊢
          by_contra hne
          obtain ⟨ch, hch⟩ := List.exists_mem_of_ne_nil _ hne
          obtain ⟨⟨cs, cid⟩, hcs, rfl⟩ := List.mem_map.mp hch
          have hcsF := List.mem_filter.mp hcs
          have hcidLt : cid < k + 1 := by have := List.mem_zipIdx hcsF.1; omega
          have hcidPar : cs.parent = some 0 := beq_iff_eq.mp hcsF.2
          have hcsBase : (schemaFor v table caps).declarations.signatures[cid]? = some cs := by
            have hz := List.mem_zipIdx hcsF.1
            simp only [Nat.zero_add, Nat.sub_zero] at hz
            rw [List.getElem?_eq_getElem (by omega), hz.2.2]
          have hcidLtE : cid < (symmetrySchema v table plan caps).declarations.signatures.length := by
            have := hext.sigs_le; omega
          have hpE := hext.base_sig_parent cid (by omega)
          rw [List.getElem?_eq_getElem hcidLtE, hcsBase] at hpE
          have hparE : ((symmetrySchema v table plan caps).declarations.signatures[cid]).parent = some 0 := by
            simpa [hcidPar] using hpE
          have hmemE : cid ∈ ((symmetrySchema v table plan caps).declarations.signatures.zipIdx.filter
              fun (child, _) => child.parent == some 0).map Prod.snd := by
            refine List.mem_map.mpr ⟨((symmetrySchema v table plan caps).declarations.signatures[cid], cid),
              List.mem_filter.mpr ⟨?_, by simp [hparE]⟩, rfl⟩
            exact List.mem_of_getElem? (i := cid) (by simp [hcidLtE])
          rw [hEmpty] at hmemE
          exact List.not_mem_nil hmemE
        · right
          rw [List.all_eq_true]
          intro atom hatom
          have hcovA := List.all_eq_true.mp hAtomCov atom hatom
          obtain ⟨cid, hcidMem, hcontains⟩ := List.any_eq_true.mp hcovA
          obtain ⟨⟨cs, cid'⟩, hcsF, rfl⟩ := List.mem_map.mp hcidMem
          obtain ⟨hcsZip, hcsPar⟩ := List.mem_filter.mp hcsF
          have hcsPar' : cs.parent = some 0 := beq_iff_eq.mp hcsPar
          have hcsGet : (symmetrySchema v table plan caps).declarations.signatures[cid']? = some cs := by
            have hz := List.mem_zipIdx hcsZip
            simp only [Nat.zero_add, Nat.sub_zero] at hz
            have hlt' : cid' < (symmetrySchema v table plan caps).declarations.signatures.length := hz.2.1
            rw [List.getElem?_eq_getElem hlt']
            exact congrArg some hz.2.2.symm
          -- Every extra sig has parent `some (1 + d.val) ≠ some 0`, so `cid' < k + 1`!
          have hcidLt : cid' < k + 1 := by
            by_contra hge
            have hge' : (schemaFor v table caps).declarations.signatures.length ≤ cid' := by omega
            obtain ⟨⟨p, _, hp⟩, _⟩ := hext.extra_sig cid' cs hge' hcsGet
            -- Check extra sigs specifically from `symmetrySchema`:
            dsimp only [symmetrySchema] at hcsGet
            rw [List.getElem?_append_right (by simp [hbaseLen]; omega)] at hcsGet
            have hmemE : cs ∈ plan.flatMap entrySignatures := List.mem_of_getElem? hcsGet
            obtain ⟨e, _, hsig⟩ := List.mem_flatMap.mp hmemE
            rw [entrySignatures, List.mem_replicate] at hsig
            rcases hsig with ⟨_, rfl⟩
            simp [signatureId] at hcsPar'
          refine List.any_eq_true.mpr ⟨cid', ?_, by rwa [htakeAt cid' hcidLt]⟩
          have hpE := hext.base_sig_parent cid' (by omega)
          rw [hcsGet, List.getElem?_eq_getElem (by omega : cid' < (schemaFor v table caps).declarations.signatures.length)] at hpE
          have hcidLtB : cid' < (schemaFor v table caps).declarations.signatures.length := by omega
          have hparBase : ((schemaFor v table caps).declarations.signatures[cid']).parent = some 0 := by
            simpa [hcsPar'] using hpE.symm
          refine List.mem_map.mpr ⟨((schemaFor v table caps).declarations.signatures[cid'], cid'),
            List.mem_filter.mpr ⟨?_, by simp [hparBase]⟩, rfl⟩
          exact List.mem_of_getElem? (i := cid') (by simp [hbaseLen, hcidLt])
    · intro otherPair hother
      obtain ⟨other, j⟩ := otherPair
      have hjlt : j < k + 1 := by have := List.mem_zipIdx hother; omega
      have hotherGet : (schemaFor v table caps).declarations.signatures[j]? = some other := by
        have hz := List.mem_zipIdx hother
        simp only [Nat.zero_add, Nat.sub_zero] at hz
        rw [List.getElem?_eq_getElem (by omega), hz.2.2]
      have hjltE : j < (symmetrySchema v table plan caps).declarations.signatures.length := by
        have := hext.sigs_le; omega
      let extOther := (symmetrySchema v table plan caps).declarations.signatures[j]
      have hotherMemE : (extOther, j) ∈ (symmetrySchema v table plan caps).declarations.signatures.zipIdx :=
        List.mem_of_getElem? (i := j) (by simp [hjltE, extOther])
      have hparOther : extOther.parent = other.parent := by
        have hp := hext.base_sig_parent j (by omega)
        rw [List.getElem?_eq_getElem hjltE, hotherGet] at hp
        simpa [extOther] using hp
      have hdisjRow := hDisj (extOther, j) hotherMemE
      rw [hParEq, hparOther] at hdisjRow
      simpa [htakeAt j hjlt] using hdisjRow
    · simpa [hMultEq] using hMult
  · intro pair hpair
    obtain ⟨fld, id⟩ := pair
    have hfldMem : (fld, id) ∈ (symmetrySchema v table plan caps).declarations.fields.zipIdx := by
      simpa [symmetrySchema] using hpair
    have hrow := hfldDecl (fld, id) hfldMem
    have hfldIn : fld ∈ (schemaFor v table caps).declarations.fields := by
      have hmem := List.mem_zipIdx hpair
      simp only [Nat.zero_add, Nat.sub_zero] at hmem
      exact hmem.2.2 ▸ List.getElem_mem hmem.2.1
    have hownerLt : fld.owner < k + 1 := by
      simp only [schemaFor, schema, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_finRange, true_and] at hfldIn
      rcases hfldIn with (rfl | rfl) | ⟨_, rfl⟩ <;> simp
    have htgtLt : fld.target < k + 1 := by
      simp only [schemaFor, schema, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_finRange, true_and] at hfldIn
      rcases hfldIn with (rfl | rfl) | ⟨_, rfl⟩ <;> simp
    simpa [List.getElem?_take_of_lt hownerLt, List.getElem?_take_of_lt htgtLt] using hrow

theorem eraseSymmetrySlots_declarations (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k)
    (plan : List (SymmetryEntry k)) (target : Lasso)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (hdecl : target.unfold.Declarations (symmetrySchema v table plan caps)) :
    (eraseSymmetrySlots k target).unfold.Declarations (schemaFor v table caps) := by
  have hext := extendedSchema_symmetrySchema v table plan caps
  have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hag := eraseSymmetrySlots_baseAgrees k target
  have hst : ∀ t, (eraseSymmetrySlots k target).unfold.state t =
      { (target.unfold.state t) with signatures := (target.unfold.state t).signatures.take (k + 1) } := by
    intro t
    have hidx : (eraseSymmetrySlots k target).index t = target.index t := by
      simp [Lasso.index, eraseSymmetrySlots]
    have hlt := target.index_lt t
    change (eraseSymmetrySlots k target).frames[(eraseSymmetrySlots k target).index t]?.getD _ = _
    rw [hidx]
    simp only [eraseSymmetrySlots, List.getElem?_map]
    cases h : target.frames[target.index t]? with
    | none =>
      have : target.index t ≥ target.frames.length := List.getElem?_eq_none_iff.mp h
      omega
    | some fr =>
      change { fr with signatures := fr.signatures.take (k + 1) } = _
      simp [Lasso.unfold, h]
  refine ⟨hdecl.1, ?_, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨hwf, hd, hinv⟩ := hdecl.2.1 t
    rw [hst t]
    refine ⟨state_wellFormed_eraseSymmetrySlots v table plan _ caps hwf,
      state_declarations_eraseSymmetrySlots v table plan _ caps hd, ?_⟩
    intro xs hxs x hx
    exact hinv xs (List.mem_of_mem_take hxs) x hx
  · intro i hi t x
    have hilt : i < k + 1 := by
      have hml : (schemaFor v table caps).mutableSignatures.length = k + 1 := by simp [schemaFor, schema]
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    have hiExt : (symmetrySchema v table plan caps).mutableSignatures[i]? = some false := by
      rw [hext.base_mutSig i (by omega)]; exact hi
    simpa [(hag t).1 i (by omega), (hag 0).1 i (by omega)] using hdecl.2.2.1 i hiExt t x
  · intro i hi t row
    have hiExt : (symmetrySchema v table plan caps).mutableFields[i]? = some false := by
      rw [hext.mutableFields_eq]; exact hi
    simpa [(hag t).2.1, (hag 0).2.1] using hdecl.2.2.2.1 i hiExt t row
  · intro i j a b ha hb hne hpar t u x hx
    have hilt : i < k + 1 := by have := (List.getElem?_eq_some_iff.mp ha).1; omega
    have hjlt : j < k + 1 := by have := (List.getElem?_eq_some_iff.mp hb).1; omega
    have hiltE : i < (symmetrySchema v table plan caps).declarations.signatures.length := by
      have := hext.sigs_le; omega
    have hjltE : j < (symmetrySchema v table plan caps).declarations.signatures.length := by
      have := hext.sigs_le; omega
    let aE := (symmetrySchema v table plan caps).declarations.signatures[i]
    let bE := (symmetrySchema v table plan caps).declarations.signatures[j]
    have hpa : aE.parent = a.parent := by
      have h := hext.base_sig_parent i (by omega)
      rw [List.getElem?_eq_getElem hiltE, ha] at h; simpa [aE] using h
    have hpb : bE.parent = b.parent := by
      have h := hext.base_sig_parent j (by omega)
      rw [List.getElem?_eq_getElem hjltE, hb] at h; simpa [bE] using h
    have hdisj := hdecl.2.2.2.2 i j aE bE (List.getElem?_eq_getElem hiltE)
      (List.getElem?_eq_getElem hjltE) hne (hpa.trans (hpar.trans hpb.symm)) t u x
    rw [(hag t).1 i (by omega)] at hdisj
    rw [(hag u).1 j (by omega)] at hdisj
    exact hdisj hx

theorem eraseSymmetrySlots_inScope (v : IR.BehavioralStructural.Validated k)
    (b : Bounds) (plan : List (SymmetryEntry k)) (target : Lasso)
    (hin : target.unfold.InScope (symmetryScopes v b plan)) :
    (eraseSymmetrySlots k target).unfold.InScope (scopes v b) := by
  have hag := eraseSymmetrySlots_baseAgrees k target
  have hscLen : (scopes v b).length = k + 1 := by simp [scopes]
  intro i sc hsc
  have hilt : i < k + 1 := by have := (List.getElem?_eq_some_iff.mp hsc).1; omega
  have hscExt : (symmetryScopes v b plan)[i]? = some sc := by
    simp only [symmetryScopes, List.getElem?_append_left (by omega : i < (scopes v b).length), hsc]
  obtain ⟨used, hnodup, hmem, hsize⟩ := hin i sc hscExt
  refine ⟨used, hnodup, fun x => ?_, hsize⟩
  rw [hmem x]
  exact exists_congr fun t => by rw [(hag t).1 i hilt]

theorem eraseSymmetrySlots_scalarFields (v : IR.BehavioralStructural.Validated k)
    (table : Vector (List IR.Behavioral.Surface.Modifiers.Modifier) k)
    (plan : List (SymmetryEntry k)) (w : Nat) (target : Lasso) (t : Nat)
    (caps : Vector (Option Nat) k := Vector.replicate k none)
    (hscal : (target.unfold.state t).scalarFields w (symmetrySchema v table plan caps).declarations = true) :
    ((eraseSymmetrySlots k target).unfold.state t).scalarFields w (schemaFor v table caps).declarations = true := by
  have hext := extendedSchema_symmetrySchema v table plan caps
  have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
    simp [schemaFor, schema]
  have hag := eraseSymmetrySlots_baseAgrees k target
  simp only [Backend.Alloy.Instance.scalarFields, List.all_eq_true] at hscal ⊢
  intro pair hpair
  obtain ⟨decl, owner⟩ := pair
  have hlt : owner < k + 1 := by have := List.mem_zipIdx hpair; omega
  have hgetBase : (schemaFor v table caps).declarations.signatures[owner]? = some decl := by
    have hmem := List.mem_zipIdx hpair
    simp only [Nat.zero_add, Nat.sub_zero] at hmem
    rw [List.getElem?_eq_getElem (by omega), hmem.2.2]
  have hltE : owner < (symmetrySchema v table plan caps).declarations.signatures.length := by
    have := hext.sigs_le; omega
  let extDecl := (symmetrySchema v table plan caps).declarations.signatures[owner]
  have hmemE : (extDecl, owner) ∈ (symmetrySchema v table plan caps).declarations.signatures.zipIdx := by
    have hgetZ : (symmetrySchema v table plan caps).declarations.signatures.zipIdx[owner]? = some (extDecl, owner) := by
      simp [hltE, extDecl]
    exact List.mem_of_getElem? hgetZ
  have hscEq : extDecl.scalar = decl.scalar := by
    have h := hext.base_sig_scalar owner (by omega)
    rw [List.getElem?_eq_getElem hltE, hgetBase] at h
    simpa [extDecl] using h
  have hrow := hscal (extDecl, owner) hmemE
  dsimp only at hrow ⊢
  rw [hscEq, (hag t).1 owner hlt, (hag t).2.2] at hrow
  exact hrow

theorem compileWithSymmetryBreaking_base (r : Request k) (b : Bounds) (fuel : Nat) (c : Compiled)
    (success : compileWithSymmetryBreaking r b fuel = .ok c) :
    ∃ base : Compiled, compile r b fuel = .ok base ∧
      let v := r.model.structural
      let plan := symmetryPlan v r.model.modifiers b
      (plan = [] ∧ c = base) ∨
      (plan ≠ [] ∧
        c.module.raw = {
          schema := symmetrySchema v r.model.modifiers plan (scopeCaps v b)
          facts := base.module.raw.facts ++ symmetryFacts v plan
          command := { base.module.raw.command with scopes := symmetryScopes v b plan } } ∧
        c.declarations = base.declarations) := by
  unfold compileWithSymmetryBreaking at success
  cases hbase : compile r b fuel with
  | error e => simp [hbase, bind, Except.bind] at success
  | ok base =>
    simp only [hbase, bind, Except.bind] at success
    refine ⟨base, rfl, ?_⟩
    dsimp only
    cases hplan : symmetryPlan r.model.structural r.model.modifiers b with
    | nil =>
      simp only [hplan, List.isEmpty_nil, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at success
      exact Or.inl ⟨rfl, success.symm⟩
    | cons e es =>
      simp only [hplan, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at success
      cases hchk : check {
          schema := symmetrySchema r.model.structural r.model.modifiers (e :: es)
            (scopeCaps r.model.structural b)
          facts := base.module.raw.facts ++ symmetryFacts r.model.structural (e :: es)
          command := { base.module.raw.command with scopes := symmetryScopes r.model.structural b (e :: es) } } with
      | error err => cases err <;> simp [hchk] at success
      | ok checked =>
        simp only [hchk, pure, Except.pure, Except.ok.injEq] at success
        subst c
        exact Or.inr ⟨List.cons_ne_nil _ _, target_check_raw _ _ hchk, rfl⟩

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Every satisfying target of `compileWithSymmetryBreaking` projects via
`eraseSymmetrySlots` to a satisfying target of the base compiled module `compile`. -/
theorem eraseSymmetrySlots_satisfies_base (r : Request k) (b : Bounds) (fuel : Nat)
    (cBase cSym : Compiled)
    (hBase : compile r b fuel = .ok cBase)
    (hSym : compileWithSymmetryBreaking r b fuel = .ok cSym)
    (target : Lasso) (sat : Satisfies cSym.module.raw target.unfold) :
    Satisfies cBase.module.raw (eraseSymmetrySlots k target).unfold := by
  obtain ⟨base', hBase', hcases⟩ := compileWithSymmetryBreaking_base r b fuel cSym hSym
  have hEq : base' = cBase := Except.ok.inj (hBase'.symm.trans hBase)
  subst base'
  obtain ⟨out⟩ := compile_output r b fuel cBase hBase
  have hbaseSchema : cBase.module.raw.schema =
      schemaFor r.model.structural r.model.modifiers (scopeCaps r.model.structural b) := by
    rw [out.module_eq]; rfl
  have hbaseScopes : cBase.module.raw.command.scopes = scopes r.model.structural b := by
    rw [out.module_eq]; rfl
  rcases hcases with ⟨_, rfl⟩ | ⟨_, hModEq, _⟩
  · -- When `plan = []`, `symmetrySchema = schemaFor` and `eraseSymmetrySlots` is a no-op on signatures `0..k`.
    have hlen : (schemaFor r.model.structural r.model.modifiers
        (scopeCaps r.model.structural b)).declarations.signatures.length = k + 1 := by
      simp [schemaFor, schema]
    have htakeEq : ∀ t, (eraseSymmetrySlots k target).unfold.state t = target.unfold.state t := by
      intro t
      have hidx : (eraseSymmetrySlots k target).index t = target.index t := by
        simp [Lasso.index, eraseSymmetrySlots]
      have hlt := target.index_lt t
      have hwf := (sat.2.2.1.2.1 t).1
      rw [hbaseSchema] at hwf
      simp only [Backend.Alloy.Instance.wellFormed, Bool.and_eq_true, beq_iff_eq, hlen] at hwf
      change (eraseSymmetrySlots k target).frames[(eraseSymmetrySlots k target).index t]?.getD _ = _
      rw [hidx]
      simp only [eraseSymmetrySlots, List.getElem?_map]
      cases h : target.frames[target.index t]? with
      | none =>
        have : target.index t ≥ target.frames.length := List.getElem?_eq_none_iff.mp h
        omega
      | some fr =>
        have hfrLen : fr.signatures.length = k + 1 := by
          have : target.unfold.state t = fr := by simp [Lasso.unfold, h]
          rw [this] at hwf; exact hwf.1.1.1
        change { fr with signatures := fr.signatures.take (k + 1) } = target.unfold.state t
        rw [List.take_of_length_le (by omega), show target.unfold.state t = fr by simp [Lasso.unfold, h]]
    have htraceEq : (eraseSymmetrySlots k target).unfold = target.unfold := by
      cases hu1 : (eraseSymmetrySlots k target).unfold
      cases hu2 : target.unfold
      have hinv : (eraseSymmetrySlots k target).inventory = target.inventory := rfl
      have hinv1 : (eraseSymmetrySlots k target).unfold.inventory = target.unfold.inventory := rfl
      rw [hu1, hu2] at hinv1
      simp only at hinv1
      subst hinv1
      congr 1
      funext t
      have ht := htakeEq t
      rw [hu1, hu2] at ht
      exact ht
    rw [htraceEq]
    exact sat
  · let v := r.model.structural
    let table := r.model.modifiers
    let plan := symmetryPlan v table b
    let caps := scopeCaps v b
    have hext := extendedSchema_symmetrySchema v table plan caps
    have hbaseLen : (schemaFor v table caps).declarations.signatures.length = k + 1 := by
      simp [schemaFor, schema]
    have hag : TraceBaseAgrees (schemaFor v table caps).declarations.signatures.length
        (eraseSymmetrySlots k target).unfold target.unfold := by
      rw [hbaseLen]; exact eraseSymmetrySlots_baseAgrees k target
    have hTypedBase := cBase.module.typed
    simp only [Module.wellTyped, Bool.and_eq_true, List.all_eq_true] at hTypedBase
    have hsatSym := sat
    rw [hModEq] at hsatSym
    refine ⟨cBase.module.typed, cBase.module.bounded, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbaseSchema]
      exact eraseSymmetrySlots_declarations v table plan target caps hsatSym.2.2.1
    · rw [hbaseScopes]
      exact eraseSymmetrySlots_inScope v b plan target hsatSym.2.2.2.1
    · intro f hf
      have hfTyped : f.wellTyped (schemaFor v table caps) 0 = true := by
        rw [← hbaseSchema]; exact hTypedBase.1.2 f hf
      have hiff := formula_holds_defined_iff_of_extended (schemaFor v table caps)
        (symmetrySchema v table plan caps) hext cBase.module.raw.command.bitwidth
        (eraseSymmetrySlots k target).unfold target.unfold hag f 0 0 hfTyped [] 0 [] []
        (fun _ hj => by omega)
      have hsymFact := hsatSym.2.2.2.2.1 f (List.mem_append_left _ hf)
      rw [hbaseSchema]
      exact ⟨hiff.2.mp hsymFact.1, hiff.1.mp hsymFact.2⟩
    · have hbodyTyped : cBase.module.raw.command.body.wellTyped (schemaFor v table caps) 0 = true := by
        rw [← hbaseSchema]; exact hTypedBase.2
      have hiff := formula_holds_defined_iff_of_extended (schemaFor v table caps)
        (symmetrySchema v table plan caps) hext cBase.module.raw.command.bitwidth
        (eraseSymmetrySlots k target).unfold target.unfold hag
        cBase.module.raw.command.body 0 0 hbodyTyped [] 0 [] [] (fun _ hj => by omega)
      rw [hbaseSchema]
      exact hiff.2.mp hsatSym.2.2.2.2.2.1
    · have hbodyTyped : cBase.module.raw.command.body.wellTyped (schemaFor v table caps) 0 = true := by
        rw [← hbaseSchema]; exact hTypedBase.2
      have hiff := formula_holds_defined_iff_of_extended (schemaFor v table caps)
        (symmetrySchema v table plan caps) hext cBase.module.raw.command.bitwidth
        (eraseSymmetrySlots k target).unfold target.unfold hag
        cBase.module.raw.command.body 0 0 hbodyTyped [] 0 [] [] (fun _ hj => by omega)
      rw [hbaseSchema]
      cases hkind : cBase.module.raw.command.kind with
      | run =>
        have hcmd := hsatSym.2.2.2.2.2.2.1
        simp only [hkind] at hcmd
        exact hiff.1.mp hcmd
      | check =>
        have hcmd := hsatSym.2.2.2.2.2.2.1
        simp only [hkind] at hcmd
        exact fun h => hcmd (hiff.1.mpr h)
    · intro t
      rw [hbaseSchema]
      exact eraseSymmetrySlots_scalarFields v table plan cBase.module.raw.command.bitwidth
        target t caps (hsatSym.2.2.2.2.2.2.2 t)

-- [proof->req~compiler-full-behavioral-correctness~1]
/-- Soundness of symmetry-broken compilation: every satisfying target of
`compileWithSymmetryBreaking` erases to a satisfying base target, decodes cleanly
via `Full.decode`, and witnesses `SourceResult` on the completed source trace. -/
theorem compiledWithSymmetryBreaking_sound (r : Request k) (b : Bounds) (fuel : Nat) (c : Compiled)
    (success : compileWithSymmetryBreaking r b fuel = .ok c)
    (p : Fin k) (primitive : (r.model.structural.core.structural.get p).origin = .integer)
    (target : Lasso) (sat : Satisfies c.module.raw target.unfold) :
    ∃ decoded : Σ o steps, ObservedLasso k o steps,
      decode r.model.structural (eraseSymmetrySlots k target) = .ok decoded ∧
      SourceResult r completeIntegers (completeTrace r.model.structural p decoded.2.2) := by
  obtain ⟨base, hbase, _⟩ := compileWithSymmetryBreaking_base r b fuel c success
  have hBaseSat := eraseSymmetrySlots_satisfies_base r b fuel base c hbase success target sat
  exact compiled_sound r b fuel base hbase p primitive (eraseSymmetrySlots k target) hBaseSat

end ClaferCompiler.Correctness.Behavioral.Full
