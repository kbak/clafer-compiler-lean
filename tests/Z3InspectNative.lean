module

public import ClaferCompiler.Driver.BehavioralSource

@[expose] public section
namespace ClaferCompiler.Tests.Z3Inspect
open Lean
open Driver.BehavioralSource (Query intervalJson modifierName request inspectRequest budget)

-- [impl->req~compiler-z3-traces~1]
def inspectJson (profile file source : String) (query : Query) : Except Driver.Diagnostic Json := do
  let p ← Frontend.Behavioral.parseAndElaborate profile file source
    |>.mapError Driver.Diagnostic.ofSource
  let r ← request p query profile
  let encoded ← inspectRequest r (budget source query)
  let v := r.model.structural
  return Json.mkObj [
    ("version", toJson "clafer-behavioral-inspect/1"),
    ("profile", toJson profile),
    ("command", match r.command with
      | .run _ => Json.mkObj [("kind", toJson "run")]
      | .check i => Json.mkObj [("kind", toJson "check"), ("assertion", toJson i.val)]
      | .checkAll indices => Json.mkObj [("kind", toJson "checkAll"),
          ("assertions", toJson (indices.map Fin.val))]),
    ("root", toJson (v.core.structural.get v.core.structural.root).id),
    ("resolved", encoded.json),
    ("declarations", toJson ((List.finRange p.elaborated.declarations.resolved.count).map fun d =>
      let row := v.core.structural.get d
      Json.mkObj [
        ("id", toJson row.id), ("name", toJson row.name),
        ("primitive", toJson (Backend.Alloy.Behavioral.Full.integerDeclaration v d)),
        ("parent", toJson (row.parent.map fun i => (v.core.structural.get i).id)),
        ("super", toJson (row.super.map fun i => (v.core.structural.get i).id)),
        ("abstract", toJson v.core.authoredAbstract[d]),
        ("localBounds", intervalJson row.localBounds), ("groupBounds", intervalJson row.groupBounds),
        ("authoredBounds", (row.authored.bind (·.localBounds)).map intervalJson |>.getD Json.null),
        ("reference", Json.mkObj [
          ("kind", toJson (match row.reference with
            | .basic => "basic" | .set _ => "set" | .bag _ => "bag")),
          ("target", toJson (row.reference.target.map fun i => (v.core.structural.get i).id))]),
        ("modifiers", toJson ((IR.Behavioral.Modifiers.effective v r.model.modifiers d).map modifierName)),
        ("referenceOwner", toJson (v.analysis.referenceOwners[d].map fun i => (v.core.structural.get i).id))]))
  ]

def run (args : List String) : IO Unit := do
  let (sourcePath, profile, query) ← match args with
    | [sourcePath, profile] => pure (sourcePath, profile, Query.model)
    | [sourcePath, profile, "--check-all"] => pure (sourcePath, profile, Query.checkAll)
    | [sourcePath, profile, "--assertion", indexStr] =>
      match indexStr.toNat? with
      | some n => pure (sourcePath, profile, Query.check n)
      | none => throw (IO.userError "invalid assertion index")
    | _ => throw (IO.userError "expected source, profile, and optional --assertion N or --check-all")
  let source ← IO.FS.readFile sourcePath
  IO.println (match inspectJson profile "input.cfr" source query with
    | .ok j => j
    | .error d => Json.mkObj [("status", toJson "error"), ("diagnostic", d.json)]).compress

end ClaferCompiler.Tests.Z3Inspect
