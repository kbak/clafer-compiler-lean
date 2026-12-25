module

public import ClaferCompiler.Driver.BehavioralSourceTrace

@[expose] public section
namespace ClaferCompiler.Tests.BehavioralSourceTrace
open Lean

-- [utest->req~compiler-behavioral-integration~1]
-- [utest->req~compiler-behavioral-qualification~1]
def run (args : List String) : IO Unit := do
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
