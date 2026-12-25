module

public import ClaferCompiler.Backend.Alloy.Behavioral.Full.Structure
public import ClaferCompiler.IR.Behavioral.RangeRules

/-! Pure compile-time analyses for full behavioral `letSet` lowering:
1. Syntactic time-invariance (`isRigid`) of lowered target relations under the
   full schema (static signatures, static `parent` field, rigid binders).
2. Variable occurrence / under-temporal occurrence (`varUsed*`) deciding whether
   a lexical binding is evaluated only at its capture time.
3. Guaranteed-singleton declaration tracking (`singleton*Decl`) deciding when a
   mutable binding denotes an exact singleton `{x}` at capture time so it can
   use `Formula.exists_` instead of finite alias capture. -/

@[expose] public section
namespace ClaferCompiler.Backend.Alloy.Behavioral.Full.LetAnalysis
open IR.Behavioral
open Backend.Alloy.Temporal

-- [impl->req~compiler-behavioral-partial-lowering~1]
def isRigidOp (k : Nat) (letRigid : List Bool) : Temporal.RelOp → Bool
  | .empty _ | .field 0 | .var _ | .ints | .integer _
  | .union | .inter | .diff | .product | .join | .transpose => true
  | .sig i => i ≤ k
  | .letVar i => letRigid[i]?.getD false
  | .field _ | .univ | .iden | .values _ | .prime => false

def isRigid (k : Nat) (letRigid : List Bool) (r : Temporal.Rel) : Bool :=
  r.code.all (isRigidOp k letRigid)

/-- `VarUsedPass` checks variable occurrences across the 7 expression sorts.
`under = true` checks any occurrence; `under = false` checks occurrences under a
time-shifting temporal operator. Exhaustion conservatively returns `true`. -/
structure VarUsedPass (k : Nat) where
  set : {n : Nat} → Bool → Nat → SetExpr k n → Bool
  collection : {n : Nat} → Bool → Nat → Expression.Collection k n → Bool
  integer : {n : Nat} → Bool → Nat → Expression.Integer k n → Bool
  collections : {n : Nat} → Bool → Nat → Expression.Collections k n → Bool
  predicate : {n : Nat} → Bool → Nat → Expression.Predicate k n → Bool
  atom : {n : Nat} → Bool → Nat → Expression.Atom k n → Bool
  formula : {n : Nat} → Bool → Nat → Expression.Formula k n → Bool

def varUsedEmpty (k : Nat) : VarUsedPass k where
  set _ _ _ := true
  collection _ _ _ := true
  integer _ _ _ := true
  collections _ _ _ := true
  predicate _ _ _ := true
  atom _ _ _ := true
  formula _ _ _ := true

def varUsedStep (next : VarUsedPass k) : VarUsedPass k where
  set under idx a := match a with
    | .empty | .this | .root | .extent _ | .thisStep _ => false
    | .var i => under && i.val == idx
    | .union a b | .inter a b | .diff a b => next.set under idx a || next.set under idx b
    | .step _ a => next.set under idx a
  collection under idx a := match a with
    | .set a => next.set under idx a
    | .literal _ => false
    | .integer a => next.integer under idx a
    | .extreme _ a => next.collection under idx a
    | .union a b | .inter a b | .diff a b =>
        next.collection under idx a || next.collection under idx b
    | .step _ a | .ofType _ a => next.collection under idx a
    | .ite c a b =>
        next.formula under idx c || next.collection under idx a || next.collection under idx b
  integer under idx a := match a with
    | .literal _ => false
    | .coerce a | .extract a | .cardinality a => next.collection under idx a
    | .binary _ a b => next.integer under idx a || next.integer under idx b
    | .negate a => next.integer under idx a
    | .fold _ ds a => next.collections under idx ds || next.integer under (idx + 1) a
    | .filteredFold _ d f a =>
        next.collection under idx d || next.formula under (idx + 1) f || next.integer under (idx + 1) a
    | .ite c a b =>
        next.formula under idx c || next.integer under idx a || next.integer under idx b
  collections under idx a := match a with
    | .nil => false
    | .cons a ds => next.collection under idx a || next.collections under idx ds
  predicate under idx a := match a with
    | .inhabited a => next.collection under idx a
    | .equal a b | .subset a b => next.collection under idx a || next.collection under idx b
    | .integerEqual a b | .less a b => next.integer under idx a || next.integer under idx b
  atom under idx a := match a with
    | .primitive a => next.predicate under idx a
    | .inContext s a => next.set under idx s || next.formula under idx a
    | .equalClosed l _ => next.set under idx l
    | .count _ arity _ dom a => next.collection under idx dom || next.formula under (idx + arity) a
  formula under idx a := match a with
    | .truth => false
    | .atom a => next.atom under idx a
    | .not a | .initially a | .finally a => next.formula under idx a
    | .and a b | .or a b | .implies a b | .iff a b | .xor a b =>
        next.formula under idx a || next.formula under idx b
    | .ite c a b =>
        next.formula under idx c || next.formula under idx a || next.formula under idx b
    | .next a | .eventually a | .always a
    | .previous a | .weakPrevious a | .once a | .historically a =>
        next.formula true idx a
    | .strongUntil a b | .weakUntil a b | .since a b | .triggered a b =>
        next.formula true idx a || next.formula true idx b
    | .quant _ dom a | .letSet dom a =>
        next.collection under idx dom || next.formula under (idx + 1) a

def varUsedAt (k : Nat) : Nat → VarUsedPass k :=
  Nat.rec (varUsedEmpty k) (fun _ next => varUsedStep next)

/-- `none` means not proved singleton; `some none` means proved singleton `{x}`
of arbitrary type; `some (some d)` means proved singleton `{x}` in `head d` at
the current state. -/
abbrev SingletonDecl (k : Nat) := Option (Option (Fin k))

def liveOwnerDecl (k : Nat) (liveOwner : Option Nat) : SingletonDecl k :=
  match liveOwner with
  | some id => if h : id < k then some (some ⟨id, h⟩) else none
  | none => none

def singletonDeclOf (k : Nat) : Option (Option Nat) → SingletonDecl k
  | none => none
  | some none => some none
  | some (some id) => some (if h : id < k then some ⟨id, h⟩ else none)

def singletonDeclToRaw : SingletonDecl k → Option (Option Nat)
  | none => none
  | some none => some none
  | some (some d) => some (some d.val)

/-- Certify that every member of a set expression lies in `head d` at the current
instant (without requiring singleton cardinality), propagating head types through
frontend `letSet`-wrapped quantifier domains. -/
def setHeadDecl (v : IR.BehavioralStructural.Validated k)
    (varElem : Vector (Option Nat) n) (liveOwner : Option Nat) : SetExpr k n → Option Nat
  | .root => some v.core.structural.root.val
  | .this => liveOwner
  | .var i => varElem[i]
  | .extent d => if integerDeclaration v d then none else some d.val
  | .thisStep (.child ch) => if integerDeclaration v ch then none else some ch.val
  | .step (.child ch) _ => if integerDeclaration v ch then none else some ch.val
  | .thisStep (.deref c) =>
      match v.analysis.referenceOwners[c] with
      | some owner => match (v.core.structural.get owner).reference.target with
        | some target => if integerDeclaration v target then none else some target.val
        | none => none
      | none => none
  | .step (.deref c) _ =>
      match v.analysis.referenceOwners[c] with
      | some owner => match (v.core.structural.get owner).reference.target with
        | some target => if integerDeclaration v target then none else some target.val
        | none => none
      | none => none
  | _ => none

def collectionHeadDecl (v : IR.BehavioralStructural.Validated k)
    (varElem : Vector (Option Nat) n) (liveOwner : Option Nat) : Expression.Collection k n → Option Nat
  | .set s => setHeadDecl v varElem liveOwner s
  | .step (.child ch) _ => if integerDeclaration v ch then none else some ch.val
  | .step (.deref c) _ =>
      match v.analysis.referenceOwners[c] with
      | some owner => match (v.core.structural.get owner).reference.target with
        | some target => if integerDeclaration v target then none else some target.val
        | none => none
      | none => none
  | _ => none

def isRootSingleton (v : IR.BehavioralStructural.Validated k) (c : Fin k) : Bool :=
  !integerDeclaration v c &&
  (v.core.structural.get c).parent == some v.core.structural.root &&
  (v.core.structural.get c).localBounds == { lower := 1, upper := .finite 1 } &&
  (List.finRange k).all fun a =>
    !(c ∈ v.analysis.ancestors[a]) || v.core.authoredAbstract[a] ||
      (v.core.structural.get a).parent == some v.core.structural.root

def uniqueParentDecl (v : IR.BehavioralStructural.Validated k) (d : Fin k) : Option (Fin k) :=
  match (v.core.structural.get d).parent with
  | some p =>
    if !integerDeclaration v p &&
       (List.finRange k).all (fun a =>
         !(d ∈ v.analysis.ancestors[a]) || v.core.authoredAbstract[a] ||
           (v.core.structural.get a).parent == some p)
    then some p else none
  | none => none

def singletonStepDecl (v : IR.BehavioralStructural.Validated k)
    (st : Step k) (base : SingletonDecl k) : SingletonDecl k :=
  match base with
  | none | some none => none
  | some (some d) =>
    match st with
    | .child c =>
      match (v.core.structural.get c).parent with
      | some p =>
        if !integerDeclaration v c &&
           p ∈ v.analysis.ancestors[d] &&
           (v.core.structural.get c).localBounds == { lower := 1, upper := .finite 1 }
        then some (some c) else none
      | none => none
    | .deref c =>
      if c ∈ v.analysis.ancestors[d] then
        match v.analysis.referenceOwners[c] with
        | some owner =>
          match (v.core.structural.get owner).reference.target with
          | some target =>
            some (if integerDeclaration v target then none else some target)
          | none => none
        | none => none
      else none
    | .parent =>
      if d != v.core.structural.root then
        some (uniqueParentDecl v d)
      else none

structure SingletonPass (k : Nat) where
  set : {n : Nat} → Expression.Ranges.Context n → Vector (Option (Option Nat)) n → Option Nat → SetExpr k n → SingletonDecl k
  collection : {n : Nat} → Expression.Ranges.Context n → Vector (Option (Option Nat)) n → Option Nat → Expression.Collection k n → SingletonDecl k

def singletonEmpty (k : Nat) : SingletonPass k where
  set _ _ _ _ := none
  collection _ _ _ _ := none

-- [impl->req~compiler-behavioral-partial-lowering~1]
def singletonStep (v : IR.BehavioralStructural.Validated k) (next : SingletonPass k) : SingletonPass k where
  set estimates varSingle liveOwner a := match a with
    | .empty => none
    | .this => liveOwnerDecl k liveOwner
    | .root => some (some v.core.structural.root)
    | .var i =>
        match singletonDeclOf k varSingle[i] with
        | some od => some od
        | none => if estimates[i].minBudget == 1 && estimates[i].budget == 1 then some none else none
    | .extent d =>
        if d == v.core.structural.root || isRootSingleton v d then some (some d) else none
    | .union _ _ | .inter _ _ | .diff _ _ => none
    | .step st a => singletonStepDecl v st (next.set estimates varSingle liveOwner a)
    | .thisStep st => singletonStepDecl v st (liveOwnerDecl k liveOwner)
  collection estimates varSingle liveOwner a := match a with
    | .set a => next.set estimates varSingle liveOwner a
    | .literal _ | .integer _ => some none
    | .extreme _ a =>
        match next.collection estimates varSingle liveOwner a with
        | some _ => some none
        | none => none
    | .union _ _ | .inter _ _ | .diff _ _ => none
    | .step st a => singletonStepDecl v st (next.collection estimates varSingle liveOwner a)
    | .ofType d a =>
        match next.collection estimates varSingle liveOwner a with
        | some (some e) => if d ∈ v.analysis.ancestors[e] then some (some e) else none
        | _ => none
    | .ite _ a b =>
        match next.collection estimates varSingle liveOwner a, next.collection estimates varSingle liveOwner b with
        | some (some da), some (some db) => some (if da == db then some da else none)
        | some _, some _ => some none
        | _, _ => none

def singletonAt (v : IR.BehavioralStructural.Validated k) : Nat → SingletonPass k :=
  Nat.rec (singletonEmpty k) (fun _ next => singletonStep v next)

def singletonRaw (v : IR.BehavioralStructural.Validated k) (fuel : Nat)
    (estimates : Expression.Ranges.Context n) (varSingle : Vector (Option (Option Nat)) n)
    (liveOwner : Option Nat) (d : Expression.Collection k n)
    (estimate : Expression.Ranges.CollectionEstimate) : Option (Option Nat) :=
  match (singletonAt v fuel).collection estimates varSingle liveOwner d with
  | some od => singletonDeclToRaw (some od)
  | none => if estimate.minBudget == 1 && estimate.budget == 1 then some none else none

end ClaferCompiler.Backend.Alloy.Behavioral.Full.LetAnalysis
