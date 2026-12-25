module

public import ClaferCompiler.Driver.BehavioralSourceTrace

@[expose] public section
namespace ClaferCompiler.Tests.BehavioralSourceTrace
open Lean
open Backend.Alloy

def atomLabel (x : Nat) : String := s!"object_{x}"

def traceJsonOf (schema : Temporal.Schema) (l : Temporal.Lasso) : String :=
  let sigs := schema.declarations.signatures.zipIdx
  let fields := schema.declarations.fields.zipIdx
  let scalarOwners := sigs.filterMap fun (s, i) => if s.scalar then some i else none
  let scalarName := fun i => Driver.Behavioral.signatureName i ++ "/" ++ (Text.Symbol.auxiliary i).name
  let sigMeta := Json.mkObj (sigs.map fun (s, i) =>
    (Driver.Behavioral.signatureName i, Json.mkObj [
      ("mutable", toJson (schema.mutableSignatures[i]?.getD false)),
      ("parent", toJson (s.parent.map Driver.Behavioral.signatureName |>.getD "univ")),
      ("abstract", toJson s.isAbstract)]))
  let fieldMeta := Json.mkObj (
    (fields.map fun (f, i) =>
      (Driver.Behavioral.fieldName f.owner i, Json.mkObj [
        ("mutable", toJson (schema.mutableFields[i]?.getD false)),
        ("arity", toJson (2 : Nat))])) ++
    (scalarOwners.map fun i =>
      (scalarName i, Json.mkObj [
        ("mutable", toJson true),
        ("arity", toJson (2 : Nat))])))
  let frames := l.frames.map fun frame =>
    let sigRows := Json.mkObj (sigs.map fun (_, i) =>
      (Driver.Behavioral.signatureName i, toJson ((frame.signatures[i]?.getD []).map fun x => [atomLabel x])))
    let fieldRows := Json.mkObj (
      (fields.map fun (f, i) =>
        (Driver.Behavioral.fieldName f.owner i, toJson ((frame.fields[i]?.getD []).map fun row => row.map atomLabel))) ++
      (scalarOwners.map fun i =>
        (scalarName i, toJson ((frame.values[i]?.getD []).map fun (x, z) => [atomLabel x, toString z]))))
    Json.mkObj [("signatures", sigRows), ("fields", fieldRows)]
  (Json.mkObj [
    ("length", toJson l.frames.length),
    ("loop", toJson l.loop),
    ("inventory", toJson (l.inventory.map atomLabel)),
    ("frames", toJson frames),
    ("signatures", sigMeta),
    ("fields", fieldMeta)]).compress

-- [utest->req~compiler-behavioral-integration~1]
-- [utest->req~compiler-full-behavioral-correctness~1]
/-- Bounds-sensitive `Driver.BehavioralSourceTrace.decode` regression on a
pigeonhole-saturated model (`final Vehicle 2..2 { phase 1..1 }`): decoding a
trace with non-`var` `live` (`mutableFields[1] = false`) succeeds when
saturated bounds are provided and fails cleanly when `bounds := none` or when
slack bounds leave `live` mutable. -/
def boundsSensitiveDecodeChecks : Except String Unit := do
  let source := "final Vehicle 2..2\n  phase 1..1\n"
  let p ← (Frontend.Behavioral.parseAndElaborate IR.BehavioralStructural.profile "pigeonhole.cfr" source)
    |>.mapError fun d => s!"elaborate failed: {d.code}: {d.message}"
  let m := p.elaborated.model
  let v := m.structural
  let findDecl (name : String) : Except String (Fin p.elaborated.declarations.resolved.count) :=
    match (List.finRange p.elaborated.declarations.resolved.count).find?
        (fun d => (v.core.structural.get d).name == name) with
    | some d => .ok d
    | none => .error s!"missing declaration {name}"
  let dRoot := v.core.structural.root
  let dVeh ← findDecl "Vehicle"
  let dPhase ← findDecl "phase"
  let bSat : Behavioral.Full.Bounds := {
    declarations := [((v.core.structural.get dRoot).id, ⟨1, false⟩),
      ((v.core.structural.get dVeh).id, ⟨2, false⟩),
      ((v.core.structural.get dPhase).id, ⟨2, false⟩)],
    objects := 5, bitwidth := 4, minSteps := 2, maxSteps := 2, values := some ⟨0, 1⟩ }
  let bSlack : Behavioral.Full.Bounds := { bSat with
    declarations := [((v.core.structural.get dRoot).id, ⟨1, false⟩),
      ((v.core.structural.get dVeh).id, ⟨2, false⟩),
      ((v.core.structural.get dPhase).id, ⟨3, false⟩)],
    objects := 6 }
  let satSchema := Behavioral.Full.schemaFor v m.modifiers (Behavioral.Full.scopeCaps v bSat)
  let unboundedSchema := Behavioral.Full.schemaFor v m.modifiers
  let slackSchema := Behavioral.Full.schemaFor v m.modifiers (Behavioral.Full.scopeCaps v bSlack)
  unless satSchema.mutableFields[1]? == some false do
    throw "expected non-var live field under pigeonhole-saturated bounds"
  unless unboundedSchema.mutableFields[1]? == some true do
    throw "expected var live field without bounds"
  unless slackSchema.mutableFields[1]? == some true do
    throw "expected var live field under slack bounds"
  let ids : IR.Behavioral.Identities p.elaborated.declarations.resolved.count 5 := {
    ids := #v[0, 1, 2, 3, 4]
    root := ⟨0, by decide⟩
    directType := #v[dRoot, dVeh, dVeh, dPhase, dPhase]
    parent := #v[none, some ⟨0, by decide⟩, some ⟨0, by decide⟩,
      some ⟨1, by decide⟩, some ⟨2, by decide⟩] }
  let frame : IR.Behavioral.Frame p.elaborated.declarations.resolved.count 5 := {
    live := Vector.replicate 5 true
    references := [] }
  let obs : Behavioral.Full.ObservedLasso p.elaborated.declarations.resolved.count 5 2 := {
    objects := ⟨ids, Vector.replicate 2 frame, ⟨0, by decide⟩⟩
    values := Vector.replicate 2 (Vector.replicate 5 0) }
  let traceText := traceJsonOf satSchema (Behavioral.Full.encode obs)
  match Driver.BehavioralSourceTrace.decode v "trace.json" traceText m.modifiers (some bSat) with
  | .ok ⟨o, steps, _⟩ =>
    unless o == 5 && steps == 2 do
      throw s!"unexpected decoded shape under saturated bounds: objects={o}, steps={steps}"
  | .error d =>
    throw s!"expected decode with saturated bounds to succeed, got {d.code}: {d.message}"
  match Driver.BehavioralSourceTrace.decode v "trace.json" traceText m.modifiers none with
  | .ok _ =>
    throw "expected decode with bounds := none to reject non-var live metadata"
  | .error d =>
    unless d.code == "behavioral.trace" do
      throw s!"expected behavioral.trace diagnostic with bounds := none, got {d.code}"
  match Driver.BehavioralSourceTrace.decode v "trace.json" traceText m.modifiers (some bSlack) with
  | .ok _ =>
    throw "expected decode with slack bounds to reject non-var live metadata"
  | .error d =>
    unless d.code == "behavioral.trace" do
      throw s!"expected behavioral.trace diagnostic with slack bounds, got {d.code}"

-- [utest->req~compiler-behavioral-integration~1]
-- [utest->req~compiler-behavioral-qualification~1]
def run (args : List String) : IO Unit := do
  if args == ["--self-test"] then
    match boundsSensitiveDecodeChecks with
    | .ok () => IO.println "ok"; return
    | .error e => throw (IO.userError e)
  let (sourcePath, tracePath, profile, boundsPath) ← match args with
    | [sourcePath, tracePath] => pure (sourcePath, tracePath, IR.BehavioralStructural.profile, none)
    | [sourcePath, tracePath, profile] => pure (sourcePath, tracePath, profile, none)
    | [sourcePath, tracePath, profile, boundsPath] => pure (sourcePath, tracePath, profile, some boundsPath)
    | _ => throw (IO.userError "expected source, Analyzer trace and optional profile/bounds")
  let source ← IO.FS.readFile sourcePath
  let trace ← IO.FS.readFile tracePath
  let boundsText ← boundsPath.mapM IO.FS.readFile
  let result : Except Driver.Diagnostic Json := do
    let p ← Frontend.Behavioral.parseAndElaborate profile "input.cfr" source
      |>.mapError Driver.Diagnostic.ofSource
    let v := p.elaborated.model.structural
    let b ← boundsText.mapM (Driver.BehavioralSource.bounds "bounds.json")
    let ⟨_, _, l⟩ ← Driver.BehavioralSourceTrace.decode v "trace.json" trace p.elaborated.model.modifiers b
    return Driver.BehavioralSourceTrace.json v.core.structural l profile
  IO.println (match result with
    | .ok j => j
    | .error d => Json.mkObj [("status", toJson "malformed"), ("diagnostic", d.json)]).compress

end ClaferCompiler.Tests.BehavioralSourceTrace
