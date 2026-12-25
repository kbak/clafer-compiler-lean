module

public import ClaferCompiler.Driver.BehavioralSource
public import ClaferCompiler.Driver.BehavioralSourceTrace

@[expose] public section
namespace ClaferCompiler.Tests.BehavioralSymmetryNative
open Lean
open Backend.Alloy
open Backend.Alloy.Behavioral.Full
open Driver.BehavioralSource

def fail (message : String) : IO α := throw (IO.userError message)

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do fail label

def isErr : Except ε α → Bool
  | .error _ => true
  | .ok _ => false

def multiLaneSource : String :=
  "abstract final Lane\n  final f ?\n  b ?\n  c 0..2\nfinal L0 : Lane\nfinal L1 : Lane\n"

def singleParentSource : String :=
  "P\n  x 0..2\n"

def multiSliceSource : String :=
  "abstract final Lane\n  final f 0..2\nfinal L0 : Lane\nfinal L1 : Lane\n"

def subtreeExactSource : String :=
  "final P\n  final A 0..2\n    B 0..2\n"

def mkBounds (decls : List (Nat × Nat × Bool)) (objects : Nat) : Bounds :=
  { declarations := decls.map fun (id, sz, ex) => (id, ⟨sz, ex⟩)
    objects := objects
    bitwidth := 4
    minSteps := 1
    maxSteps := 3
    values := some ⟨0, 1⟩ }

def multiLaneBounds : Bounds :=
  -- 0=root, 1=Lane, 2=f, 3=b, 4=c, 5=L0, 6=L1 (7=int implicit)
  mkBounds [(0, 1, true), (1, 2, false), (2, 2, false), (3, 3, false),
    (4, 4, false), (5, 1, false), (6, 1, false)] 12

def singleParentBounds (exactChild : Bool) : Bounds :=
  -- 0=root, 1=P, 2=x (3=int implicit)
  mkBounds [(0, 1, true), (1, 1, false), (2, 2, exactChild)] 4

def multiSliceBounds (fScope : Nat) : Bounds :=
  -- 0=root, 1=Lane, 2=f, 3=L0, 4=L1 (5=int implicit)
  mkBounds [(0, 1, true), (1, 2, false), (2, fScope, false), (3, 1, false), (4, 1, false)] (fScope + 4)

def subtreeExactBounds (exactB : Bool) : Bounds :=
  -- 0=root, 1=P, 2=A, 3=B (4=int implicit)
  mkBounds [(0, 1, true), (1, 1, false), (2, 2, false), (3, 2, exactB)] 6

def planSummary (source : String) (b : Bounds) :
    IO (List (String × String × Nat)) := do
  match Frontend.Behavioral.parseAndElaborate "behavioral-0.5.8/v2" "model.cfr" source with
  | .error d => fail ("parse failed: " ++ d.message)
  | .ok parsed =>
    let m := parsed.elaborated.model
    let v := m.structural
    let plan := symmetryPlan v m.modifiers b
    return plan.map fun e =>
      let name := (v.core.structural.get e.decl).name
      let tag := match e.kind with
        | .staticPartition _ upper slices => s!"mech1:{upper}:{slices.length}"
        | .temporalOrder _ _ prune .none => s!"mech2:none:{prune}"
        | .temporalOrder _ _ prune (.strictParents ps) => s!"mech2:strict:{ps.length}:{prune}"
        | .temporalOrder _ _ prune (.nonStrictParents ps) => s!"mech2:nonstrict:{ps.length}:{prune}"
      (name, tag, e.slotCount)

def boundsJson (decls : List (Nat × Nat × Bool)) (objects : Nat) : String :=
  let ds := String.intercalate "," (decls.map fun (id, sz, ex) =>
    s!"\{\"id\":{id},\"size\":{sz},\"exact\":{if ex then "true" else "false"}}")
  s!"\{\"version\":\"clafer-behavioral-bounds/2\",\"profile\":\"behavioral-0.5.8/v2\",\"objects\":{objects},\"bitwidth\":4,\"minSteps\":1,\"maxSteps\":3,\"declarations\":[{ds}],\"integers\":\{\"lower\":0,\"upper\":1}}"

-- [utest->req~compiler-full-behavioral-correctness~1]
def run : IO Unit := do
  let multiPlan ← planSummary multiLaneSource multiLaneBounds
  check s!"unexpected multiLane plan: {repr multiPlan}" <|
    multiPlan == [("f", "mech1:1:2", 2), ("b", "mech2:strict:2:true", 3), ("c", "mech2:nonstrict:2:true", 4)]
  let singlePlan ← planSummary singleParentSource (singleParentBounds false)
  check s!"unexpected singleParent plan: {repr singlePlan}" <|
    singlePlan == [("x", "mech2:none:true", 2)]
  let exactPlan ← planSummary singleParentSource (singleParentBounds true)
  check s!"unexpected exact-guarded plan: {repr exactPlan}" <|
    exactPlan == [("x", "mech2:none:false", 2)]
  -- Mechanism 1 with sliceSize >= 2 and total (4) < dScope (5), plus total (4) > dScope (3) fallback.
  let slicePlan ← planSummary multiSliceSource (multiSliceBounds 5)
  check s!"unexpected multiSlice total<dScope plan: {repr slicePlan}" <|
    slicePlan == [("f", "mech1:2:2", 4)]
  let fallbackPlan ← planSummary multiSliceSource (multiSliceBounds 3)
  check s!"unexpected multiSlice total>dScope fallback plan: {repr fallbackPlan}" <|
    fallbackPlan == [("f", "mech2:nonstrict:2:true", 3)]
  -- Descendant exact=true in containmentSubtree disables Mechanism 1 and ghost pruning.
  let subNoExact ← planSummary subtreeExactSource (subtreeExactBounds false)
  check s!"unexpected subtree non-exact plan: {repr subNoExact}" <|
    subNoExact == [("A", "mech1:2:1", 2), ("B", "mech2:none:true", 2)]
  let subExact ← planSummary subtreeExactSource (subtreeExactBounds true)
  check s!"unexpected subtree descendant-exact plan: {repr subExact}" <|
    subExact == [("A", "mech2:none:false", 2), ("B", "mech2:none:false", 2)]
  let bJson := boundsJson [(0, 1, true), (1, 2, false), (2, 2, false), (3, 3, false),
    (4, 4, false), (5, 1, false), (6, 1, false)] 12
  let baseProd ← match Driver.BehavioralSource.compile "model.cfr" multiLaneSource "bounds.json" bJson .model none none false with
    | .ok p => pure p | .error d => fail ("base compile failed: " ++ d.message)
  let symProd ← match Driver.BehavioralSource.compile "model.cfr" multiLaneSource "bounds.json" bJson .model none none true with
    | .ok p => pure p | .error d => fail ("sym compile failed: " ++ d.message)
  let baseSigs := baseProd.parsed.elaborated.declarations.resolved.count + 1
  check "base compile must not add extra signatures" <|
    baseProd.compiled.module.raw.schema.declarations.signatures.length == baseSigs
  check "symmetry compile must add 9 lone slot signatures (2+3+4)" <|
    symProd.compiled.module.raw.schema.declarations.signatures.length == baseSigs + 9
  check "all added slots must be lone child signatures" <|
    (symProd.compiled.module.raw.schema.declarations.signatures.drop baseSigs).all fun s =>
      s.parent.isSome && s.multiplicity == .lone
  check "symmetry Alloy output must contain lone sig and releases" <|
    (symProd.text.splitOn "lone sig").length > 1 && (symProd.text.splitOn "releases").length > 1
  check "base Alloy output must not contain lone sig slots" <|
    (baseProd.text.splitOn "lone sig").length == 1
  IO.println "behavioral symmetry-breaking plan, slots, releases and render checks passed"

-- [utest->req~compiler-behavioral-integration~1]
-- [utest->req~compiler-full-behavioral-correctness~1]
def decodeWitness (args : List String) : IO Unit := do
  let (sourcePath, boundsPath, tracePath, profile) ← match args with
    | [sourcePath, boundsPath, tracePath] =>
      pure (sourcePath, boundsPath, tracePath, IR.BehavioralStructural.profile)
    | [sourcePath, boundsPath, tracePath, profile] =>
      pure (sourcePath, boundsPath, tracePath, profile)
    | _ => fail "expected source, bounds, Analyzer trace and optional profile"
  let source ← IO.FS.readFile sourcePath
  let boundsText ← IO.FS.readFile boundsPath
  let trace ← IO.FS.readFile tracePath
  let p ← match Frontend.Behavioral.parseAndElaborate profile "input.cfr" source with
    | .ok p => pure p | .error d => fail ("elaborate failed: " ++ d.message)
  let b ← match Driver.BehavioralSource.bounds "bounds.json" boundsText with
    | .ok b => pure b | .error d => fail ("bounds failed: " ++ d.message)
  let v := p.elaborated.model.structural
  let mods := p.elaborated.model.modifiers
  check "symmetryBreaking=true without bounds must fail" <|
    isErr (Driver.BehavioralSourceTrace.decode v "trace.json" trace mods none true)
  if !(symmetryPlan v mods b).isEmpty then
    check "base decode must reject symmetry-broken trace schema" <|
      isErr (Driver.BehavioralSourceTrace.decode v "trace.json" trace mods)
  let ⟨_, _, l⟩ ← match Driver.BehavioralSourceTrace.decode v "trace.json" trace mods
      (bounds := some b) (symmetryBreaking := true) with
    | .ok x => pure x
    | .error d => fail ("symmetry decode failed: " ++ d.message)
  let ⟨_, _, l2⟩ ← match Driver.BehavioralSourceTrace.decodeWithSymmetryBreaking v "trace.json" trace b mods with
    | .ok x => pure x
    | .error d => fail ("decodeWithSymmetryBreaking failed: " ++ d.message)
  let j := Driver.BehavioralSourceTrace.json v.core.structural l profile
  let j2 := Driver.BehavioralSourceTrace.json v.core.structural l2 profile
  check "decode and decodeWithSymmetryBreaking must agree" <| j.compress == j2.compress
  IO.println j.compress

def runArgs (args : List String) : IO Unit :=
  match args with
  | [] => run
  | "decode" :: rest => decodeWitness rest
  | _ => fail "expected no arguments or: decode SOURCE BOUNDS TRACE [PROFILE]"

end ClaferCompiler.Tests.BehavioralSymmetryNative
