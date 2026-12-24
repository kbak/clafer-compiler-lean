module

public import ClaferCompiler.Backend.Alloy.Behavioral.Full.Structure
public import ClaferCompiler.IR.Behavioral.ModifierLowering

@[expose] public section
namespace ClaferCompiler.Backend.Alloy.Behavioral.Full
open IR.BehavioralStructural
open IR.Behavioral

-- [impl->req~compiler-trace-assurance~1]
/-- Check whether a declaration effectively carries the given surface modifier
directly or through inheritance. -/
def hasEffectiveModifier (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (d : Fin k) (m : Surface.Modifiers.Modifier) : Bool :=
  (IR.Behavioral.Modifiers.effective v table d).contains m

/-- One monotone least-fixed-point step over a memoized table of known
statically final declarations. A non-primitive declaration is statically final
if it is the root, is an effectively `final` child of a statically final parent,
or is an abstract declaration whose concrete subtypes are all statically final. -/
def staticChainStep (v : Validated k)
    (hasFinal : Vector Bool k)
    (known : Vector Bool k) : Vector Bool k :=
  Vector.ofFn fun d =>
    known[d] ||
    (!integerDeclaration v d &&
      (d == v.core.structural.root ||
       (match (v.core.structural.get d).parent with
        | some q => hasFinal[d] && known[q]
        | none => false) ||
       (v.core.authoredAbstract[d] &&
        (List.finRange k).all fun a =>
          !(v.analysis.ancestors[a].contains d) || v.core.authoredAbstract[a] || known[a])))

/-- Memoized bounded least-fixed-point iteration over `Fin k` (converges in at
most `k` steps and stops early once a step reaches a fixed point). -/
def staticChainTableLoop (v : Validated k) (hasFinal : Vector Bool k) :
    Nat → Vector Bool k → Vector Bool k :=
  Nat.rec (fun known => known) (fun _ recur known =>
    let next := staticChainStep v hasFinal known
    if next == known then known else recur next)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Memoized table of statically final declarations for `v` and `table`. -/
def staticChainTable (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Vector Bool k :=
  let hasFinal := Vector.ofFn fun d => hasEffectiveModifier v table d .final
  staticChainTableLoop v hasFinal k (Vector.replicate k false)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Bounded least fixed point over `Fin k` (converges in at most `k` steps). -/
def staticChain (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) : Bool :=
  (staticChainTable v table)[d]

def allStaticWith (v : Validated k) (chain : Vector Bool k) : Bool :=
  (List.finRange k).all fun d =>
    v.core.authoredAbstract[d] || integerDeclaration v d ||
    v.analysis.ancestors[d].any (fun c => chain[c])

/-- Every non-primitive concrete declaration belongs to at least one statically
final ancestor chain, so live membership never changes over time. -/
def allStatic (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Bool :=
  allStaticWith v (staticChainTable v table)

def staticRefFieldWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) (d : Fin k) : Bool :=
  chain[d] &&
  (hasEffectiveModifier v table d .final || hasEffectiveModifier v table d .finalref) &&
  match (v.core.structural.get d).reference.target with
  | some target => !integerDeclaration v target
  | none => false

/-- A declared non-primitive object reference field whose head pool is statically
final and carries effective `final` or `finalref` never changes over time.
Integer-target references share the mutable scalar table and remain mutable. -/
def staticRefField (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) : Bool :=
  staticRefFieldWith v table (staticChainTable v table) d

/-- Heads stability for `d` is implied by the static liveness encoding. -/
def staticFinalHeads (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) : Bool :=
  staticChain v table d

def staticFinalRefWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) (d : Fin k) : Bool :=
  match v.analysis.referenceOwners[d] with
  | none => true
  | some owner => staticRefFieldWith v table chain owner

/-- Per-head reference stability for `d` is vacuous when `d` has no reference
owner and implied by non-`var` `rawDeref owner` when its owner's field is static. -/
def staticFinalRef (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) : Bool :=
  staticFinalRefWith v table (staticChainTable v table) d

-- [impl->req~compiler-trace-assurance~1]
/-- Schema specialized for the model's effective modifiers. Declarations and
signature mutability remain identical to `schema v`, preserving layout and
trace representation while marking statically immutable fields non-`var`. -/
def schemaFor (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Temporal.Schema :=
  let chain := staticChainTable v table
  { declarations := (schema v).declarations
    mutableSignatures := (schema v).mutableSignatures
    mutableFields := [false, !allStaticWith v chain] ++
      (List.finRange k).map fun d => !staticRefFieldWith v table chain d }

/-- A concrete non-root non-primitive declaration belonging to at least one
statically final ancestor chain. -/
def isStaticConcreteWith (v : Validated k) (chain : Vector Bool k) (d : Fin k) : Bool :=
  d != v.core.structural.root && !v.core.authoredAbstract[d] &&
  !integerDeclaration v d && v.analysis.ancestors[d].any (fun c => chain[c])

def hasNonRootStaticWith (v : Validated k) (chain : Vector Bool k) : Bool :=
  (List.finRange k).any (isStaticConcreteWith v chain)

def hasNonRootStatic (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Bool :=
  hasNonRootStaticWith v (staticChainTable v table)

def staticPoolWith (v : Validated k) (chain : Vector Bool k) : Temporal.Rel :=
  union (((List.finRange k).filter (isStaticConcreteWith v chain)).map directPool)

def staticPool (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Temporal.Rel :=
  staticPoolWith v (staticChainTable v table)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- For mixed static/dynamic models with concrete non-root static declarations,
one quantifier-free invariant fixes live membership for their flat union of
direct pools without emitting per-declaration `letSet` stability expansions.
All-static models fix `live` in the schema. -/
def staticLivenessFacts (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : List Temporal.Formula :=
  let chain := staticChainTable v table
  if !allStaticWith v chain && hasNonRootStaticWith v chain then
    let sp := staticPoolWith v chain
    [.unary .always (.equal (.inter sp (live v)) (.inter sp (.prime (live v))))]
  else []

def compiledModifierExpansionsWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) (d : Fin k) :
    Surface.Modifiers.Modifier → List (Surface.Modifiers.Placement k × Expression.Formula k 0)
  | .initial => [(.parents d, ModifierLowering.modifierInitial d)]
  | .final =>
    (if chain[d] then []
     else [(.all, ModifierLowering.modifierStable
       (ModifierLowering.modifierView d (.heads d))
       (ModifierLowering.modifierView d (.heads d)))]) ++
    (if staticFinalRefWith v table chain d then []
     else [(.heads d, ModifierLowering.modifierStable
       (ModifierLowering.modifierView d (.reference d))
       (ModifierLowering.modifierView d (.reference d)))])
  | .finalref =>
    if staticFinalRefWith v table chain d then []
    else [(.heads d, ModifierLowering.modifierStable
      (ModifierLowering.modifierView d (.reference d))
      (ModifierLowering.modifierView d (.reference d)))]
  | .finaltarget =>
    [(.all, ModifierLowering.modifierStable
      (ModifierLowering.modifierView d (.targets d))
      (ModifierLowering.modifierView d (.targets d)))]

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Modifier obligations remaining after eliminating heads/reference stability
constraints already guaranteed by `schemaFor` and `staticLivenessFacts`.
`initial` and `finaltarget` are always retained; explicit core erasure keeps
the full unoptimized expansion. -/
def compiledModifierExpansions (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) :
    Surface.Modifiers.Modifier → List (Surface.Modifiers.Placement k × Expression.Formula k 0) :=
  compiledModifierExpansionsWith v table (staticChainTable v table) d

def compiledObligations (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) :
    List (Surface.Modifiers.Placement k × Expression.Formula k 0) :=
  let chain := staticChainTable v table
  (List.finRange k).flatMap fun d =>
    (IR.Behavioral.Modifiers.effective v table d).flatMap
      (compiledModifierExpansionsWith v table chain d)

end ClaferCompiler.Backend.Alloy.Behavioral.Full
