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

/-- One monotone least-fixed-point step for static finality chains.
A non-primitive declaration is statically final if it is the root, is an
effectively `final` child of a statically final parent, or is an abstract
declaration whose concrete subtypes are all statically final. -/
def staticChainStep (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (known : Fin k → Bool) (d : Fin k) : Bool :=
  known d ||
  (!integerDeclaration v d &&
    (d == v.core.structural.root ||
     (match (v.core.structural.get d).parent with
      | some q => hasEffectiveModifier v table d .final && known q
      | none => false) ||
     (v.core.authoredAbstract[d] &&
      (List.finRange k).all fun a =>
        !(v.analysis.ancestors[a].contains d) || v.core.authoredAbstract[a] || known a)))

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Bounded least fixed point over `Fin k` (converges in at most `k` steps). -/
def staticChain (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Fin k → Bool :=
  Nat.repeat (staticChainStep v table) k (fun _ => false)

/-- Every non-primitive concrete declaration belongs to at least one statically
final ancestor chain, so live membership never changes over time. -/
def allStatic (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Bool :=
  (List.finRange k).all fun d =>
    v.core.authoredAbstract[d] || integerDeclaration v d ||
    v.analysis.ancestors[d].any (staticChain v table)

/-- A declared non-primitive object reference field whose head pool is statically
final and carries effective `final` or `finalref` never changes over time.
Integer-target references share the mutable scalar table and remain mutable. -/
def staticRefField (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) : Bool :=
  staticChain v table d &&
  (hasEffectiveModifier v table d .final || hasEffectiveModifier v table d .finalref) &&
  match (v.core.structural.get d).reference.target with
  | some target => !integerDeclaration v target
  | none => false

/-- Heads stability for `d` is implied by the static liveness encoding. -/
def staticFinalHeads (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) : Bool :=
  staticChain v table d

/-- Per-head reference stability for `d` is vacuous when `d` has no reference
owner and implied by non-`var` `rawDeref owner` when its owner's field is static. -/
def staticFinalRef (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) : Bool :=
  match v.analysis.referenceOwners[d] with
  | none => true
  | some owner => staticRefField v table owner

-- [impl->req~compiler-trace-assurance~1]
/-- Schema specialized for the model's effective modifiers. Declarations and
signature mutability remain identical to `schema v`, preserving layout and
trace representation while marking statically immutable fields non-`var`. -/
def schemaFor (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Temporal.Schema where
  declarations := (schema v).declarations
  mutableSignatures := (schema v).mutableSignatures
  mutableFields := [false, !allStatic v table] ++
    (List.finRange k).map fun d => !staticRefField v table d

def hasNonRootStatic (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Bool :=
  (List.finRange k).any fun d =>
    d != v.core.structural.root && !integerDeclaration v d && staticChain v table d

def staticPool (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : Temporal.Rel :=
  union (((List.finRange k).filter fun d =>
    !integerDeclaration v d && staticChain v table d).map (pool v))

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- For mixed static/dynamic models, one quantifier-free invariant fixes live
membership for every statically final pool without emitting per-declaration
`letSet` stability expansions. All-static models fix `live` in the schema. -/
def staticLivenessFacts (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) : List Temporal.Formula :=
  if !allStatic v table && hasNonRootStatic v table then
    [.unary .always (.equal (.inter (staticPool v table) (live v))
      (.prime (.inter (staticPool v table) (live v))))]
  else []

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Modifier obligations remaining after eliminating heads/reference stability
constraints already guaranteed by `schemaFor` and `staticLivenessFacts`.
`initial` and `finaltarget` are always retained; explicit core erasure keeps
the full unoptimized expansion. -/
def compiledModifierExpansions (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) :
    Surface.Modifiers.Modifier → List (Surface.Modifiers.Placement k × Expression.Formula k 0)
  | .initial => [(.parents d, ModifierLowering.modifierInitial d)]
  | .final =>
    (if staticFinalHeads v table d then []
     else [(.all, ModifierLowering.modifierStable
       (ModifierLowering.modifierView d (.heads d))
       (ModifierLowering.modifierView d (.heads d)))]) ++
    (if staticFinalRef v table d then []
     else [(.heads d, ModifierLowering.modifierStable
       (ModifierLowering.modifierView d (.reference d))
       (ModifierLowering.modifierView d (.reference d)))])
  | .finalref =>
    if staticFinalRef v table d then []
    else [(.heads d, ModifierLowering.modifierStable
      (ModifierLowering.modifierView d (.reference d))
      (ModifierLowering.modifierView d (.reference d)))]
  | .finaltarget =>
    [(.all, ModifierLowering.modifierStable
      (ModifierLowering.modifierView d (.targets d))
      (ModifierLowering.modifierView d (.targets d)))]

def compiledObligations (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) :
    List (Surface.Modifiers.Placement k × Expression.Formula k 0) :=
  (List.finRange k).flatMap fun d =>
    (IR.Behavioral.Modifiers.effective v table d).flatMap (compiledModifierExpansions v table d)

end ClaferCompiler.Backend.Alloy.Behavioral.Full
