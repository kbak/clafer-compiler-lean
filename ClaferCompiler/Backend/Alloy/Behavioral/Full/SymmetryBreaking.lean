module

public import ClaferCompiler.Backend.Alloy.Behavioral.Full.Compile
public import ClaferCompiler.Backend.Alloy.Temporal.Semantics

@[expose] public section
namespace ClaferCompiler.Backend.Alloy.Behavioral.Full
open IR.BehavioralStructural
open IR.Behavioral

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Concrete non-primitive declarations inheriting from (or equal to) `c`. -/
def concreteSubtypes (v : Validated k) (c : Fin k) : List (Fin k) :=
  (List.finRange k).filter fun q =>
    !v.core.authoredAbstract[q] && !integerDeclaration v q && v.analysis.ancestors[q].contains c

/-- One monotone step of containment-subtree reachability over `Fin k`:
if `e'` is in the subtree and `e` has declared parent `q` with `q ∈ ancestors[e']`,
then `e` is in the subtree. -/
def subtreeStep (v : Validated k) (inSub : Vector Bool k) : Vector Bool k :=
  Vector.ofFn fun e =>
    inSub[e] ||
    match (v.core.structural.get e).parent with
    | some q => (List.finRange k).any fun e' => inSub[e'] && v.analysis.ancestors[e'].contains q
    | none => false

/-- Bounded least-fixed-point iteration for containment-subtree reachability. -/
def subtreeLoop (v : Validated k) : Nat → Vector Bool k → Vector Bool k :=
  Nat.rec (fun s => s) (fun _ recur s =>
    let next := subtreeStep v s
    if next == s then s else recur next)

/-- Least fixed point of declarations reachable via containment from `seed`. -/
def containmentSubtree (v : Validated k) (seed : Fin k → Bool) : Vector Bool k :=
  subtreeLoop v k (Vector.ofFn seed)

/-- True iff no declaration in `d`'s containment subtree has an ancestor carrying
an `exact = true` declaration scope in `b`. -/
def noExactInSubtree (v : Validated k) (b : Bounds) (d : Fin k) : Bool :=
  let sub := containmentSubtree v (fun e => e == d)
  (List.finRange k).all fun e =>
    !sub[e] || v.analysis.ancestors[e].all fun a => !(declaredScope v b a).exact

/-- Parent tie-break mode for Mechanism 2 temporal first-appearance ordering. -/
inductive TemporalTieBreak (k : Nat) where
  /-- Single parent or undistinguished parents: `prevAlive R (currAlive → prevAlive)`. -/
  | none
  /-- Multiple distinguished singleton parents (`directScope ≤ 1`) with `card.high = 1`:
  strict `<` parent-order tie-break. -/
  | strictParents (parents : List (Fin k))
  /-- Multiple distinguished singleton parents (`directScope ≤ 1`) with arbitrary `card.high`:
  non-strict `≤` parent-order tie-break. -/
  | nonStrictParents (parents : List (Fin k))
  deriving DecidableEq, BEq

/-- Verified symmetry-breaking mechanism chosen for one concrete declaration `d : Fin k`. -/
inductive SymmetryKind (k : Nat) where
  /-- Mechanism 1: static per-parent atom partitioning (`DisjointParentSlices`) for a
  `staticChain` concrete child `d` with finite `card.high = upper` and disjoint parent
  slices `(parentDecl, sliceSize)`. -/
  | staticPartition (parentDecl : Fin k) (upper : Nat) (slices : List (Fin k × Nat))
  /-- Mechanism 2: pure-future temporal first-appearance sibling-slot ordering (`Releases`)
  over `slotCount` `lone sig` slots, with static prefix packing, optional ever-live
  pruning (`pruneUnused`), and optional parent-order tie-breaker (`tieBreak`). -/
  | temporalOrder (parentDecl : Fin k) (slotCount : Nat) (pruneUnused : Bool)
      (tieBreak : TemporalTieBreak k)
  deriving DecidableEq, BEq

/-- Planned symmetry-breaking entry with its allocated starting signature ID `startSig`. -/
structure SymmetryEntry (k : Nat) where
  decl : Fin k
  startSig : Nat
  kind : SymmetryKind k
  deriving DecidableEq, BEq

def SymmetryKind.slotCount : SymmetryKind k → Nat
  | .staticPartition _ _ slices => slices.foldl (fun acc p => acc + p.2) 0
  | .temporalOrder _ n _ _ => n

def SymmetryEntry.slotCount (e : SymmetryEntry k) : Nat := e.kind.slotCount

def totalSlotCount (plan : List (SymmetryEntry k)) : Nat :=
  plan.foldl (fun acc e => acc + e.slotCount) 0

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Classify whether a declaration `d` is eligible for Mechanism 1 (static per-parent
atom partitioning) or Mechanism 2 (temporal first-appearance sibling-slot ordering). -/
def classifyDecl (v : Validated k) (chain : Vector Bool k) (b : Bounds) (d : Fin k) :
    Option (SymmetryKind k) :=
  if d == v.core.structural.root || v.core.authoredAbstract[d] || integerDeclaration v d then
    none
  else
    let dScope := (directScope v b d).size
    if dScope < 2 then none
    else match (v.core.structural.get d).parent with
    | none => none
    | some c =>
      if integerDeclaration v c || v.analysis.ancestors[d].contains c then none
      else
        let parents := concreteSubtypes v c
        let noExact := noExactInSubtree v b d
        let mech1 : Option (SymmetryKind k) :=
          if chain[d] && chain[c] && noExact && !parents.isEmpty &&
              parents.all (fun q => chain[q]) then
            match (v.core.structural.get d).localBounds.upper with
            | .finite upper =>
              if upper == 0 then none
              else
                let slices := parents.map fun q => (q, (directScope v b q).size * upper)
                let total := slices.foldl (fun acc p => acc + p.2) 0
                if 1 ≤ total && total ≤ dScope then
                  some (.staticPartition c upper slices)
                else none
            | .unbounded => none
          else none
        match mech1 with
        | some kind => some kind
        | none =>
          let activeParents := parents.filter fun q => 0 < (directScope v b q).size
          let tieBreak : TemporalTieBreak k :=
            if activeParents.length ≥ 2 &&
                activeParents.all (fun q => (directScope v b q).size ≤ 1) then
              match (v.core.structural.get d).localBounds.upper with
              | .finite 1 => .strictParents activeParents
              | _ => .nonStrictParents activeParents
            else .none
          some (.temporalOrder c dScope noExact tieBreak)

def buildSymmetryPlan (v : Validated k) (chain : Vector Bool k) (b : Bounds)
    (nextSig : Nat) (ds : List (Fin k)) : List (SymmetryEntry k) :=
  ds.foldr
    (fun d recur n =>
      match classifyDecl v chain b d with
      | none => recur n
      | some kind =>
        let entry : SymmetryEntry k := ⟨d, n, kind⟩
        entry :: recur (n + entry.slotCount))
    (fun _ => [])
    nextSig

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Compute the symmetry-breaking plan for `v`, `table`, and `b`. -/
def symmetryPlan (v : Validated k) (table : Vector (List Surface.Modifiers.Modifier) k)
    (b : Bounds) : List (SymmetryEntry k) :=
  buildSymmetryPlan v (staticChainTable v table) b (k + 1) (List.finRange k)

def entrySignatures (e : SymmetryEntry k) : List Alloy.Signature :=
  List.replicate e.slotCount { parent := some (signatureId e.decl), multiplicity := .lone }

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Extend `schemaFor v table` with disjoint `lone sig` slot subsignatures for each
planned declaration, marking each planned `directPool` abstract so its slot
subsignatures partition it exactly. Fields and base signature IDs `0..k` are unchanged. -/
def symmetrySchema (v : Validated k) (table : Vector (List Surface.Modifiers.Modifier) k)
    (plan : List (SymmetryEntry k))
    (caps : Vector (Option Nat) k := Vector.replicate k none) : Temporal.Schema :=
  let base := schemaFor v table caps
  let baseSigs := base.declarations.signatures.zipIdx.map fun (sig, i) =>
    if plan.any (fun e => signatureId e.decl == i) then { sig with isAbstract := true }
    else sig
  let extraSigs := plan.flatMap entrySignatures
  { declarations := { signatures := baseSigs ++ extraSigs, fields := base.declarations.fields }
    mutableSignatures := base.mutableSignatures ++ List.replicate extraSigs.length false
    mutableFields := base.mutableFields }

def symmetryScopes (v : Validated k) (b : Bounds)
    (plan : List (SymmetryEntry k)) : List Scope :=
  scopes v b ++ List.replicate (totalSlotCount plan) ⟨1, false⟩

def binaryUnion : List Temporal.Rel → Temporal.Rel
  | [] => .empty .binary
  | r :: rs => rs.foldl Temporal.Rel.union r

def parentOrderLtPairsAcc (ps : List (Fin k)) : List (Fin k) × List Temporal.Rel :=
  ps.foldr
    (fun p acc =>
      (p :: acc.1, acc.1.map (fun q => Temporal.Rel.product (directPool p) (directPool q)) ++ acc.2))
    ([], [])

def parentOrderLtPairs (ps : List (Fin k)) : List Temporal.Rel :=
  (parentOrderLtPairsAcc ps).2

def parentOrderLePairsAcc (ps : List (Fin k)) : List (Fin k) × List Temporal.Rel :=
  ps.foldr
    (fun p acc =>
      (p :: acc.1, (p :: acc.1).map (fun q => Temporal.Rel.product (directPool p) (directPool q)) ++ acc.2))
    ([], [])

def parentOrderLePairs (ps : List (Fin k)) : List Temporal.Rel :=
  (parentOrderLePairsAcc ps).2

/-- Strict `<` parent-order binary relation `⋃_{r < s} (directPool p_r → directPool p_s)`. -/
def parentOrderLt (ps : List (Fin k)) : Temporal.Rel :=
  binaryUnion (parentOrderLtPairs ps)

/-- Non-strict `≤` parent-order binary relation `⋃_{r ≤ s} (directPool p_r → directPool p_s)`. -/
def parentOrderLe (ps : List (Fin k)) : Temporal.Rel :=
  binaryUnion (parentOrderLePairs ps)

/-- Static prefix packing: `some (sig (base + i + 1)) implies some (sig (base + i))`. -/
def prefixPackingFacts (base n : Nat) : List Temporal.Formula :=
  (List.range (n - 1)).map fun i =>
    .binary .implies (.mult .some (.sig (base + i + 1))) (.mult .some (.sig (base + i)))

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Mechanism 1 facts: per-parent disjoint slice binding `(slot . parent) ⊆ directPool q`,
live-at-0 restriction `slot ⊆ live v`, and within-slice static prefix packing. -/
def staticPartitionSlicesFacts (v : Validated k) (off : Nat)
    (slices : List (Fin k × Nat)) : List Temporal.Formula :=
  slices.foldr
    (fun pair recur o =>
      let (q, sliceSize) := pair
      let slotFacts := (List.range sliceSize).flatMap fun i =>
        let s := Temporal.Rel.sig (o + i)
        [.subset (.join s parent) (directPool q),
         .subset s (live v)]
      slotFacts ++ prefixPackingFacts o sliceSize ++ recur (o + sliceSize))
    (fun _ => [])
    off

def slotAlive (v : Validated k) (sigId : Nat) : Temporal.Formula :=
  .mult .some (.inter (.sig sigId) (live v))

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Mechanism 2 adjacent-slot pure-future `Releases` ordering fact:
- `.none`: `prevAlive releases (currAlive implies prevAlive)`
- `.strictParents ps`: `prevAlive releases (currAlive implies (prevAlive and (prev.parent -> curr.parent) in parentOrderLt ps))`
- `.nonStrictParents ps`: `prevAlive releases (currAlive implies (prevAlive and (prev.parent -> curr.parent) in parentOrderLe ps))`. -/
def adjacentOrderFact (v : Validated k) (tieBreak : TemporalTieBreak k)
    (prevSig currSig : Nat) : Temporal.Formula :=
  let prevAlive := slotAlive v prevSig
  let currAlive := slotAlive v currSig
  let rhs := match tieBreak with
    | .none => .binary .implies currAlive prevAlive
    | .strictParents ps =>
      let ok := Temporal.Formula.subset
        (.product (.join (.sig prevSig) parent) (.join (.sig currSig) parent))
        (parentOrderLt ps)
      .binary .implies currAlive (.binary .conj prevAlive ok)
    | .nonStrictParents ps =>
      let ok := Temporal.Formula.subset
        (.product (.join (.sig prevSig) parent) (.join (.sig currSig) parent))
        (parentOrderLe ps)
      .binary .implies currAlive (.binary .conj prevAlive ok)
  .binary .releases prevAlive rhs

def temporalOrderFacts (v : Validated k) (d : Fin k) (startSig slotCount : Nat)
    (pruneUnused : Bool) (tieBreak : TemporalTieBreak k) : List Temporal.Formula :=
  (if pruneUnused then
    [.all (directPool d) (.unary .eventually (.subset (.var 0) (live v)))]
   else []) ++
  prefixPackingFacts startSig slotCount ++
  (List.range (slotCount - 1)).map fun i =>
    adjacentOrderFact v tieBreak (startSig + i) (startSig + i + 1)

def entryFacts (v : Validated k) (e : SymmetryEntry k) : List Temporal.Formula :=
  match e.kind with
  | .staticPartition _ _ slices => staticPartitionSlicesFacts v e.startSig slices
  | .temporalOrder _ slotCount pruneUnused tieBreak =>
    temporalOrderFacts v e.decl e.startSig slotCount pruneUnused tieBreak

-- [impl->req~compiler-full-behavioral-correctness~1]
def symmetryFacts (v : Validated k) (plan : List (SymmetryEntry k)) : List Temporal.Formula :=
  plan.flatMap (entryFacts v)

/-- Erase auxiliary symmetry-breaking slot subsignatures (indices `≥ k + 1`) from a
target lasso, recovering a base-schema lasso over `0..k` with identical fields,
values, inventory, and loop. -/
def eraseSymmetrySlots (k : Nat) (l : Temporal.Lasso) : Temporal.Lasso where
  inventory := l.inventory
  frames := l.frames.map fun f => { f with signatures := f.signatures.take (k + 1) }
  loop := l.loop
  nonempty := by simpa using l.nonempty
  loopValid := by simpa using l.loopValid

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Opt-in behavioral compiler entry point adding verified static per-parent atom
partitioning (Mechanism 1) and pure-future temporal first-appearance sibling-slot
ordering (Mechanism 2). Leaves `compile` bit-for-bit unchanged. -/
def compileWithSymmetryBreaking (r : Request k) (b : Bounds) (fuel : Nat) :
    Except IR.Structural.Diagnostic Compiled := do
  let base ← compile r b fuel
  let v := r.model.structural
  let plan := symmetryPlan v r.model.modifiers b
  if plan.isEmpty then
    return base
  else
    let raw : Temporal.Module := {
      schema := symmetrySchema v r.model.modifiers plan (scopeCaps v b)
      facts := base.module.raw.facts ++ symmetryFacts v plan
      command := { base.module.raw.command with scopes := symmetryScopes v b plan } }
    match Temporal.check raw with
    | .error .unsupportedBounds => throw (error "behavioral.target-bounds")
    | .error .malformedSyntax => throw (error "behavioral.internal-target")
    | .ok checked => return ⟨checked, base.declarations⟩

end ClaferCompiler.Backend.Alloy.Behavioral.Full
