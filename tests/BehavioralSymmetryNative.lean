module

public import ClaferCompiler.Driver.BehavioralSource

@[expose] public section
namespace ClaferCompiler.Tests.BehavioralSymmetryNative
open Backend.Alloy
open Backend.Alloy.Behavioral.Full
open Driver.BehavioralSource

def fail (message : String) : IO α := throw (IO.userError message)

def check (label : String) (ok : Bool) : IO Unit :=
  unless ok do fail label

def multiLaneSource : String :=
  "abstract final Lane\n  final f ?\n  b ?\n  c 0..2\nfinal L0 : Lane\nfinal L1 : Lane\n"

def singleParentSource : String :=
  "P\n  x 0..2\n"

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

end ClaferCompiler.Tests.BehavioralSymmetryNative
