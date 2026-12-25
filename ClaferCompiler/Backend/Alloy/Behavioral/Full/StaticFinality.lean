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

/-- Minimum number of live children per live parent at `t = 0`:
mandatory lower multiplicity, or at least `1` when effectively `initial`. -/
def initChildLower (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k) : Nat :=
  let l := (v.core.structural.get d).localBounds.lower
  if hasEffectiveModifier v table d .initial then max l 1 else l

/-- One monotone step computing conservative lower bounds on the number of
distinct live instances of each non-primitive declaration at `t = 0`:
- the synthetic root has at least `1` live instance;
- a child `d` of parent `q` has at least `known[q] * childLower[d]` live
  instances (disjoint across distinct parents under fixed-parent semantics);
- any supertype `d` has at least the sum of `known[c]` over its direct subtypes
  `c` (pairwise disjoint under acyclic single inheritance).
When `cap = some c`, values are clamped at `c` to prevent unbounded growth on
cyclic unsatisfiable models while preserving every threshold `s < c`. -/
def minInitLiveStep (v : Validated k) (childLower : Vector Nat k) (cap : Option Nat)
    (known : Vector Nat k) : Vector Nat k :=
  Vector.ofFn fun d =>
    if integerDeclaration v d then 0
    else
      let fromRoot := if d == v.core.structural.root then 1 else 0
      let fromParent := match (v.core.structural.get d).parent with
        | some q => known[q] * childLower[d]
        | none => 0
      let fromSubtypes := ((List.finRange k).filter fun c =>
        !integerDeclaration v c && (v.core.structural.get c).super == some d).foldl
        (fun acc c => acc + known[c]) 0
      let raw := max known[d] (max fromRoot (max fromParent fromSubtypes))
      match cap with
      | some c => min c raw
      | none => raw

/-- Memoized bounded iteration for `minInitLiveStep` (at most `k` steps,
stopping early at a fixed point). -/
def minInitLiveLoop (v : Validated k) (childLower : Vector Nat k) (cap : Option Nat) :
    Nat → Vector Nat k → Vector Nat k :=
  Nat.rec (fun known => known) (fun _ recur known =>
    let next := minInitLiveStep v childLower cap known
    if next == known then known else recur next)

/-- Optional upper clamp derived from `scopeCaps`: `maxScope + 1` when at least
one finite scope cap is present, so any saturation threshold `s ≤ maxScope` is
preserved while preventing growth beyond `maxScope + 1`. -/
def minInitLiveCap (scopeCaps : Vector (Option Nat) k) : Option Nat :=
  let caps := scopeCaps.toList.filterMap id
  if caps.isEmpty then none else some (caps.foldl max 0 + 1)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Memoized conservative lower bounds on distinct live instances of each
declaration at `t = 0`. -/
def minInitLiveTable (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Vector Nat k :=
  let childLower := Vector.ofFn fun d => initChildLower v table d
  minInitLiveLoop v childLower (minInitLiveCap scopeCaps) k (Vector.replicate k 0)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Conservative lower bound on distinct live instances of `d` at `t = 0`. -/
def minInitLive (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Nat :=
  (minInitLiveTable v table scopeCaps)[d]

/-- One monotone least-fixed-point step over a memoized table of known
statically immutable declarations (whose ever-live instances remain live at all
times `t : Nat`). A non-primitive declaration is statically live if it is:
1. the synthetic root;
2. an effectively `final` child of a statically live parent;
3. a pigeonhole-saturated mandatory child (`card.low ≥ 1`, `minInit[q] ≥ 1`,
   and trace-wide scope `s ≤ minInit[q] * card.low`) of a statically live parent;
4. an abstract declaration whose concrete subtypes are all statically live. -/
def staticChainStep (v : Validated k)
    (hasFinal : Vector Bool k)
    (minInit : Vector Nat k)
    (scopeCaps : Vector (Option Nat) k)
    (known : Vector Bool k) : Vector Bool k :=
  Vector.ofFn fun d =>
    known[d] ||
    (!integerDeclaration v d &&
      (d == v.core.structural.root ||
       (match (v.core.structural.get d).parent with
        | some q =>
          known[q] &&
            (hasFinal[d] ||
              match scopeCaps[d] with
              | some s =>
                let l := (v.core.structural.get d).localBounds.lower
                0 < l && 0 < minInit[q] && s ≤ minInit[q] * l
              | none => false)
        | none => false) ||
       (v.core.authoredAbstract[d] &&
        (List.finRange k).all fun a =>
          !(v.analysis.ancestors[a].contains d) || v.core.authoredAbstract[a] || known[a])))

/-- Memoized bounded least-fixed-point iteration over `Fin k` (converges in at
most `k` steps and stops early once a step reaches a fixed point). -/
def staticChainTableLoop (v : Validated k) (hasFinal : Vector Bool k)
    (minInit : Vector Nat k) (scopeCaps : Vector (Option Nat) k) :
    Nat → Vector Bool k → Vector Bool k :=
  Nat.rec (fun known => known) (fun _ recur known =>
    let next := staticChainStep v hasFinal minInit scopeCaps known
    if next == known then known else recur next)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Memoized table of statically live declarations for `v`, `table`, and
optional per-declaration trace-wide scope caps `scopeCaps`. -/
def staticChainTable (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Vector Bool k :=
  let hasFinal := Vector.ofFn fun d => hasEffectiveModifier v table d .final
  let minInit := if (minInitLiveCap scopeCaps).isSome then
    minInitLiveTable v table scopeCaps
  else
    Vector.replicate k 0
  staticChainTableLoop v hasFinal minInit scopeCaps k (Vector.replicate k false)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- Bounded least fixed point over `Fin k` (converges in at most `k` steps). -/
def staticChain (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Bool :=
  (staticChainTable v table scopeCaps)[d]

def allStaticWith (v : Validated k) (chain : Vector Bool k) : Bool :=
  (List.finRange k).all fun d =>
    v.core.authoredAbstract[d] || integerDeclaration v d ||
    v.analysis.ancestors[d].any (fun c => chain[c])

/-- Every non-primitive concrete declaration belongs to at least one statically
live ancestor chain, so live membership never changes over time. -/
def allStatic (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Bool :=
  allStaticWith v (staticChainTable v table scopeCaps)

def staticRefFieldWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) (d : Fin k) : Bool :=
  chain[d] &&
  (hasEffectiveModifier v table d .final || hasEffectiveModifier v table d .finalref) &&
  match (v.core.structural.get d).reference.target with
  | some target => !integerDeclaration v target
  | none => false

/-- A declared non-primitive object reference field whose head pool is statically
live and carries effective `final` or `finalref` never changes over time.
Integer-target references share the mutable scalar table and are stabilized
separately via `staticIntRefFacts`. -/
def staticRefField (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Bool :=
  staticRefFieldWith v table (staticChainTable v table scopeCaps) d

/-- A declaration whose head pool is statically live, carries effective `final`
or `finalref`, and resolves to an integer-target reference owner. -/
def staticIntRefDeclWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) (d : Fin k) : Bool :=
  chain[d] &&
  (hasEffectiveModifier v table d .final || hasEffectiveModifier v table d .finalref) &&
  match v.analysis.referenceOwners[d] with
  | some owner =>
    match (v.core.structural.get owner).reference.target with
    | some target => integerDeclaration v target
    | none => false
  | none => false

def staticIntRefDecl (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Bool :=
  staticIntRefDeclWith v table (staticChainTable v table scopeCaps) d

/-- Heads stability for `d` is implied by the static liveness encoding. -/
def staticFinalHeads (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Bool :=
  staticChain v table d scopeCaps

def staticFinalRefWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) (d : Fin k) : Bool :=
  match v.analysis.referenceOwners[d] with
  | none => true
  | some owner =>
    staticRefFieldWith v table chain owner || staticIntRefDeclWith v table chain d

/-- Per-head reference stability for `d` is vacuous when `d` has no reference
owner, implied by non-`var` `rawDeref owner` for static object references, and
implied by the quantifier-free `staticIntRefFacts` invariant for static
integer-target references. -/
def staticFinalRef (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Bool :=
  staticFinalRefWith v table (staticChainTable v table scopeCaps) d

-- [impl->req~compiler-trace-assurance~1]
/-- Schema specialized for the model's effective modifiers and optional
declaration scope caps. Declarations and signature mutability remain identical
to `schema v`, preserving layout and trace representation while marking
statically immutable fields non-`var`. -/
def schemaFor (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Temporal.Schema :=
  let chain := staticChainTable v table scopeCaps
  { declarations := (schema v).declarations
    mutableSignatures := (schema v).mutableSignatures
    mutableFields := [false, !allStaticWith v chain] ++
      (List.finRange k).map fun d => !staticRefFieldWith v table chain d }

/-- A concrete non-root non-primitive declaration belonging to at least one
statically live ancestor chain. -/
def isStaticConcreteWith (v : Validated k) (chain : Vector Bool k) (d : Fin k) : Bool :=
  d != v.core.structural.root && !v.core.authoredAbstract[d] &&
  !integerDeclaration v d && v.analysis.ancestors[d].any (fun c => chain[c])

def hasNonRootStaticWith (v : Validated k) (chain : Vector Bool k) : Bool :=
  (List.finRange k).any (isStaticConcreteWith v chain)

def hasNonRootStatic (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Bool :=
  hasNonRootStaticWith v (staticChainTable v table scopeCaps)

def staticPoolWith (v : Validated k) (chain : Vector Bool k) : Temporal.Rel :=
  union (((List.finRange k).filter (isStaticConcreteWith v chain)).map directPool)

def staticPool (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Temporal.Rel :=
  staticPoolWith v (staticChainTable v table scopeCaps)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- For mixed static/dynamic models with concrete non-root static declarations,
one quantifier-free invariant fixes live membership for their flat union of
direct pools without emitting per-declaration `letSet` stability expansions.
All-static models fix `live` in the schema. -/
def staticLivenessFacts (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : List Temporal.Formula :=
  let chain := staticChainTable v table scopeCaps
  if !allStaticWith v chain && hasNonRootStaticWith v chain then
    let sp := staticPoolWith v chain
    [.unary .always (.equal (.inter sp (live v)) (.inter sp (.prime (live v))))]
  else []

/-- A concrete non-primitive declaration covered by at least one statically
immutable integer-target reference declaration. -/
def isStaticIntRefConcreteWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) (c : Fin k) : Bool :=
  !v.core.authoredAbstract[c] && !integerDeclaration v c &&
  v.analysis.ancestors[c].any (staticIntRefDeclWith v table chain)

def hasStaticIntRefWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) : Bool :=
  (List.finRange k).any (isStaticIntRefConcreteWith v table chain)

def hasStaticIntRef (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Bool :=
  hasStaticIntRefWith v table (staticChainTable v table scopeCaps)

def staticIntRefPoolWith (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (chain : Vector Bool k) : Temporal.Rel :=
  union (((List.finRange k).filter (isStaticIntRefConcreteWith v table chain)).map directPool)

def staticIntRefPool (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : Temporal.Rel :=
  staticIntRefPoolWith v table (staticChainTable v table scopeCaps)

-- [impl->req~compiler-full-behavioral-correctness~1]
/-- For models with statically live `final`/`finalref` integer-target
references, one quantifier-free invariant fixes scalar values on the live heads
of their concrete direct pools (`staticIntRefPool & live`), eliminating
per-declaration `letSet` reference-stability expansions without constraining
hidden scalar values on never-live occurrences. -/
def staticIntRefFacts (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) : List Temporal.Formula :=
  let chain := staticChainTable v table scopeCaps
  if hasStaticIntRefWith v table chain then
    let sh := Temporal.Rel.inter (staticIntRefPoolWith v table chain) (live v)
    [.unary .always (.equal
      (.inter (.values 0) (.product sh .ints))
      (.inter (.prime (.values 0)) (.product sh .ints)))]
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
constraints already guaranteed by `schemaFor`, `staticLivenessFacts`, and
`staticIntRefFacts`. `initial` and `finaltarget` are always retained; explicit
core erasure keeps the full unoptimized expansion. -/
def compiledModifierExpansions (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k) (d : Fin k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) :
    Surface.Modifiers.Modifier → List (Surface.Modifiers.Placement k × Expression.Formula k 0) :=
  compiledModifierExpansionsWith v table (staticChainTable v table scopeCaps) d

def compiledObligations (v : Validated k)
    (table : Vector (List Surface.Modifiers.Modifier) k)
    (scopeCaps : Vector (Option Nat) k := Vector.replicate k none) :
    List (Surface.Modifiers.Placement k × Expression.Formula k 0) :=
  let chain := staticChainTable v table scopeCaps
  (List.finRange k).flatMap fun d =>
    (IR.Behavioral.Modifiers.effective v table d).flatMap
      (compiledModifierExpansionsWith v table chain d)

end ClaferCompiler.Backend.Alloy.Behavioral.Full
