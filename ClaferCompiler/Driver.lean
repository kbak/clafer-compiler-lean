module

public import ClaferCompiler.Driver.Decode
public import ClaferCompiler.Driver.Source
public import ClaferCompiler.Driver.Behavioral
public import ClaferCompiler.Driver.BehavioralSource
public import ClaferCompiler.Driver.ExplicitRich
public import ClaferCompiler.Backend.Alloy.Print

@[expose] public section
/-! Native resolved-IR and source-text integration.
[impl->req~compiler-cli~1]
[impl->req~compiler-pipeline-correctness~1]
[impl->req~compiler-build~1] -/

namespace ClaferCompiler.Driver
open Backend.Alloy

def version : String := "clafer-compiler 0.1.0\nprofiles: m1-effective; m2-source (selected static)\n" ++
  "ir: clafer-ir/1; bounds: clafer-bounds/1 (IR), clafer-bounds/2 (source)\n" ++
  "semantics: 486db69a533f4ec66fd763cc1bac47e402dc8e76\n" ++
  "haskell-reference: dbc06d37ef23eb9186d1016e3bf678858621e92d\n" ++
  "source-text: selected static; compilation does not run a solver"
  ++ "\nbehavioral: behavioral-core/1; clafer-behavioral-ir/1; clafer-behavioral-bounds/1"
  ++ "\nbehavioral-source: behavioral-0.5.8/v2, behavioral-rich-core/1, behavioral-abstract-multiplicity/1, behavioral-initializer-clocks/1; clafer-behavioral-bounds/2"
  ++ "\nbehavioral-source-policy: literal-empty-navigation/1; warnings: clafer-warning/1"

def usage : String := "usage: clafer-compiler --version | --help\n" ++
  "       clafer-compiler compile-ir INPUT --bounds BOUNDS --output OUTPUT\n" ++
  "       clafer-compiler compile-source INPUT --bounds BOUNDS --output OUTPUT\n" ++
  "       clafer-compiler compile-behavioral-ir INPUT --bounds BOUNDS --output OUTPUT\n" ++
  "       clafer-compiler compile-behavioral-source INPUT --bounds BOUNDS --output OUTPUT\n" ++
  "       clafer-compiler compile-behavioral-explicit INPUT --bounds BOUNDS --output OUTPUT\n" ++
  "         [--assertion N | --check-all | --scenario FILE [--owner ID]] [--symmetry-breaking]\n" ++
  "         [--objects N] [--bitwidth N] [--diagnostics text|json]\n" ++
  "Behavioral compilation accepts --format alloy|json; source/explicit also accept rich|core|rich-json|core-json.\n" ++
  "Use - for stdin/stdout (only one input may use stdin).\n" ++
  "Bounds are required; no inference or solver execution."

def response (args : List String) : Option String :=
  if args == ["--version"] then some version else none

structure Options where
  input : String
  bounds : String
  output : String
  objects : Option Nat := none
  bitwidth : Option Nat := none
  source : Bool := false
  behavioral : Bool := false
  formatJson : Bool := false
  behavioralSource : Bool := false
  assertion : Option Nat := none
  checkAll : Bool := false
  scenario : Option String := none
  owner : Option Nat := none
  explicit : Bool := false
  explicitFormat : String := "alloy"
  symmetryBreaking : Bool := false

def argumentError (message : String) : Diagnostic :=
  { code := "cli.arguments", phase := "arguments", message }

def valueOptions : List String :=
  ["--bounds", "--output", "--objects", "--bitwidth", "--diagnostics", "--format",
   "--assertion", "--scenario", "--owner"]

def flagOptions : List String :=
  ["--check-all", "--symmetry-breaking"]

def parseOptions (args : List String) : Except Diagnostic (List (String × String) × List String) := do
  let (pending, pairs, flags) ← args.foldlM
    (fun (state : Option String × List (String × String) × List String) value =>
      match state.1 with
      | none =>
        if flagOptions.contains value then do
          if state.2.2.contains value then throw (argumentError "duplicate option")
          pure (none, state.2.1, value :: state.2.2)
        else if !valueOptions.contains value then
          throw (argumentError "unknown option")
        else pure (some value, state.2.1, state.2.2)
      | some key => do
        if !valueOptions.contains key then
          throw (argumentError "unknown option")
        if state.2.1.any (fun entry => entry.1 == key) then throw (argumentError "duplicate option")
        pure (none, (key, value) :: state.2.1, state.2.2)) (none, [], [])
  if pending.isSome then throw (argumentError "missing option value")
  return (pairs.reverse, flags.reverse)

def options (args : List String) : Except Diagnostic Options := do
  let command :: input :: rest := args | throw (argumentError usage)
  if !["compile-ir", "compile-source", "compile-behavioral-ir", "compile-behavioral-source", "compile-behavioral-explicit"].contains command then
    throw (argumentError usage)
  if input.isEmpty then throw (argumentError "empty input path")
  let (pairs, flags) ← parseOptions rest
  let get := fun key => (pairs.find? (fun entry => entry.1 == key)).map Prod.snd
  let checkAll := flags.contains "--check-all"
  let symmetryBreaking := flags.contains "--symmetry-breaking"
  let some bounds := get "--bounds" | throw (argumentError "--bounds is required")
  let some output := get "--output" | throw (argumentError "--output is required")
  if bounds.isEmpty || output.isEmpty then throw (argumentError "empty path")
  if input == "-" && bounds == "-" then throw (argumentError "both inputs cannot use stdin")
  if let some format := get "--diagnostics" then
    if format != "text" && format != "json" then throw (argumentError "unknown diagnostic format")
  if let some format := get "--format" then
    if command == "compile-behavioral-source" || command == "compile-behavioral-explicit" then
      unless ["alloy", "json", "rich", "core", "rich-json", "core-json"].contains format do
        throw (argumentError "unknown behavioral output format")
      if command == "compile-behavioral-explicit" && format == "json" then
        throw (argumentError "select rich-json or core-json for explicit input")
      if ["rich", "rich-json"].contains format &&
          ((get "--assertion").isSome || checkAll || (get "--scenario").isSome) then
        throw (argumentError "rich export requires the model; use core export for a selected query")
    else if command != "compile-behavioral-ir" || !(format == "alloy" || format == "json") then
      throw (argumentError "--format requires behavioral compilation")
  if symmetryBreaking && command != "compile-behavioral-source" then
    throw (argumentError "--symmetry-breaking requires compile-behavioral-source")
  if symmetryBreaking &&
      ["rich", "core", "rich-json", "core-json"].contains ((get "--format").getD "alloy") then
    throw (argumentError "--symmetry-breaking requires alloy or json output format")
  if (["--assertion", "--scenario", "--owner"].any (fun key => (get key).isSome) || checkAll) &&
      command != "compile-behavioral-source" then
    throw (argumentError "property/scenario options require compile-behavioral-source")
  let selectedQueries :=
    (if (get "--assertion").isSome then 1 else 0) +
    (if checkAll then 1 else 0) +
    (if (get "--scenario").isSome then 1 else 0)
  if selectedQueries > 1 then
    throw (argumentError "select at most one of --assertion, --check-all, or --scenario")
  if (get "--owner").isSome && (get "--scenario").isNone then
    throw (argumentError "--owner requires --scenario")
  if get "--scenario" == some "" then throw (argumentError "empty scenario path")
  if get "--scenario" == some "-" && (input == "-" || bounds == "-") then
    throw (argumentError "only one input may use stdin")
  let number := fun key => (get key).mapM fun value => do
    let some n := value.toNat? | throw (argumentError "expected natural-number option")
    if value != toString n then throw (argumentError "expected canonical natural-number option")
    return n
  return ⟨input, bounds, output, ← number "--objects", ← number "--bitwidth",
    command == "compile-source", command == "compile-behavioral-ir", get "--format" == some "json",
    command == "compile-behavioral-source", ← number "--assertion", checkAll, get "--scenario", ← number "--owner",
    command == "compile-behavioral-explicit", (get "--format").getD "alloy", symmetryBreaking⟩

def explicitText (format : String) (j : Lean.Json) : String :=
  (if format.endsWith "-json" then j.compress else j.pretty) ++ "\n"

def sourceOutput (p : BehavioralSource.Product) (format : String)
    (warnings : List Frontend.Behavioral.Warning) : Except Diagnostic String := do
  if ["rich", "core", "rich-json", "core-json"].contains format &&
      !IR.BehavioralStructural.explicitProfile p.profile then
    throw {
      code := "behavioral.profile", phase := "serialization", category := .unsupported
      message := "explicit output requires a rich/core profile" : Diagnostic }
  if ["core", "core-json"].contains format then
    return explicitText format (← ExplicitCore.encode p.request (p.fuel + 1) warnings (profile := p.profile))
  else if ["rich", "rich-json"].contains format then
    return explicitText format (← ExplicitRich.encode p.parsed (BehavioralSource.budget p.parsed.source.source .model))
  else return if format == "json" then p.json.compress ++ "\n" else p.text

def compileExplicit (inputFile input boundsFile boundsText format : String)
    (objects bitwidth : Option Nat) : Except Diagnostic (String × List Frontend.Behavioral.Warning) := do
  let n ← Decode.parse inputFile input true
  let kind ← Decode.string (← Decode.field n "version")
  if kind == "clafer-explicit-rich/1" || kind == "clafer-explicit-rich/2" then
    let p ← ExplicitRich.decode inputFile input
    let selected ← BehavioralSource.selectedProfile boundsFile boundsText
    if selected != (← Decode.string (← Decode.field n "profile")) then
      throw { code := "behavioral.profile", phase := "bounds", category := .unsupported, message := "explicit input and bounds profiles must match" : Diagnostic }
    let compiled ← BehavioralSource.compileReport p.source.file p.source.source boundsFile boundsText .model objects bitwidth
    return (← sourceOutput compiled.product format compiled.warnings, compiled.warnings)
  else if kind == "clafer-explicit-core/1" || kind == "clafer-explicit-core/2" then
    if ["rich", "rich-json"].contains format then
      throw { code := "explicit.intent-unavailable", phase := "serialization", category := .unsupported, message := "core input has no authored rich intent; use the rich export" : Diagnostic }
    let ⟨_, compiled⟩ ← ExplicitCore.compile inputFile input boundsFile boundsText objects bitwidth
    return (if ["core", "core-json"].contains format then explicitText format compiled.core else compiled.text, compiled.warnings)
  else throw { code := "explicit.version", phase := "decode", category := .unsupported, message := "unsupported explicit version" : Diagnostic }

/-- Recognize diagnostic pairs only in the option suffix, never path arguments. -/
def jsonDiagnostics (args : List String) : Bool :=
  ((args.drop 2).foldl (fun (state : Bool × Bool × Bool) token =>
    if state.2.1 then (false, false, state.2.2 || token == "json")
    else if state.1 then (false, false, state.2.2)
    else if token == "--diagnostics" then (false, true, state.2.2)
    else if valueOptions.contains token then (true, false, state.2.2)
    else (false, false, state.2.2)) (false, false, false)).2.2

def sourceName (d : Structural.DeclarationMap) : Text.SourceName := {
  displayName := d.name, logicalFile := d.source.map (·.file)
  startByte := d.source.map (·.startByte), endByte := d.source.map (·.endByte) }

def declarationNames (m : Module) (ds : List Structural.DeclarationMap) : Text.Names := {
  signatures := (List.range m.schema.signatures.length).map fun i =>
    (ds.find? (fun d => d.signature == i)).map sourceName
  fields := (List.range m.schema.fields.length).map fun i =>
    (ds.find? (fun d => d.containment == some i || d.dereference == some i)).map sourceName }

/-- Pure handoff retains source IDs and generated byte maps for both input profiles. -/
structure Product where
  text : String
  declarations : List Structural.DeclarationMap
  mappings : List Text.Mapping

def renderProduct (m : CheckedModule) (declarations : List Structural.DeclarationMap) :
    Except Diagnostic Product := do
  let rendered ← Text.render m (declarationNames m.raw declarations) |>.mapError fun _ =>
    { code := "compiler.render", phase := "serialization", category := .operational
      message := "generated text failed checked reconstruction" : Diagnostic }
  return ⟨rendered.text, declarations, rendered.mappings⟩

def compileText (inputFile input boundsFile boundsText : String)
    (objects bitwidth : Option Nat := none) : Except Diagnostic Product := do
  let raw ← Decode.document inputFile input
  let admitted ← IR.Structural.validateDocument "clafer-ir/1" "m1-effective" raw
    |>.mapError (admissionDiagnostic inputFile)
  let b ← Decode.bounds boundsFile boundsText
  let b := { b with objects := objects.getD b.objects, bitwidth := bitwidth.getD b.bitwidth }
  let compiled ← Structural.compile admitted b
    |>.mapError (backendDiagnostic boundsFile (admissionDiagnostic inputFile))
  renderProduct compiled.module compiled.declarations

def compileSource (inputFile input boundsFile boundsText : String)
    (objects bitwidth : Option Nat := none) : Except Diagnostic Product := do
  let compiled ← Source.compile inputFile input boundsFile boundsText objects bitwidth
  renderProduct compiled.module compiled.encoded.declarations

def logicalFile (path : String) : String :=
  if path == "-" then "<stdin>" else (System.FilePath.mk path).fileName.getD "<input>"

def readInput (path : String) : IO (Except Diagnostic String) := do
  try
    let bytes ← if path == "-" then (← IO.getStdin).readBinToEnd else IO.FS.readBinFile path
    return match String.fromUTF8? bytes with
    | some text => .ok text
    | none => .error {
        code := "input.utf8", phase := "decode", file := logicalFile path
        message := "input is not valid UTF-8" }
  catch _ =>
    return .error {
      code := "io.read", phase := "io", category := .operational
      file := logicalFile path, message := "cannot read input" }

/-- Exclusive sibling creation keeps rename on the destination filesystem.
Only an owned temporary file is removed on failure; output is never pre-truncated. -/
def writeOutput (path text : String) : IO Unit := do
  if path == "-" then
    let stdout ← IO.getStdout
    stdout.putStr text
    stdout.flush
  else
    let target := System.FilePath.mk path
    let parent := target.parent.getD "."
    let temp := parent / s!".clafer-compiler-{← IO.rand 0 18446744073709551615}.tmp"
    let handle ← IO.FS.Handle.mk temp .writeNew
    try
      handle.putStr text
      handle.flush
      IO.FS.rename temp target
    catch error =>
      try IO.FS.removeFile temp catch _ => pure ()
      throw error

def emitDiagnostic (json : Bool) (d : Diagnostic) : IO UInt32 := do
  (← IO.getStderr).putStrLn (if json then d.json.compress else d.text)
  return d.category.exitCode

-- [impl->req~compiler-behavioral-integration~1]
-- [impl->req~compiler-behavioral-property-commands~1]
def behavioralQuery (opts : Options) : IO (Except Diagnostic BehavioralSource.Query) := do
  if opts.checkAll then return .ok .checkAll
  if let some index := opts.assertion then return .ok (.check index)
  if let some path := opts.scenario then
    return (← readInput path).map fun source =>
      .run ⟨logicalFile path, source, opts.owner⟩
  return .ok .model

def run (args : List String) : IO UInt32 := do
  if let some text := response args then
    IO.println text
    return 0
  if args == ["--help"] then
    IO.println usage
    return 0
  let json := jsonDiagnostics args
  match options args with
  | .error d => emitDiagnostic json d
  | .ok opts =>
    match ← readInput opts.input with
    | .error d => emitDiagnostic json d
    | .ok input =>
      match ← readInput opts.bounds with
      | .error d => emitDiagnostic json d
      | .ok bounds =>
        let query ← behavioralQuery opts
        let result := if opts.explicit then
          compileExplicit (logicalFile opts.input) input (logicalFile opts.bounds) bounds opts.explicitFormat opts.objects opts.bitwidth
        else if opts.behavioralSource then
          (query.bind fun q => BehavioralSource.compileReport (logicalFile opts.input) input
            (logicalFile opts.bounds) bounds q opts.objects opts.bitwidth opts.symmetryBreaking).bind (fun p => do
              return (← sourceOutput p.product opts.explicitFormat p.warnings, p.warnings))
        else if opts.behavioral then
          (Behavioral.compileText (logicalFile opts.input) input (logicalFile opts.bounds)
            bounds opts.objects opts.bitwidth).map (fun p =>
              (if opts.formatJson then p.json.compress ++ "\n" else p.text, []))
        else if opts.source then
          (compileSource (logicalFile opts.input) input (logicalFile opts.bounds) bounds opts.objects opts.bitwidth).map (fun p => (p.text, []))
        else (compileText (logicalFile opts.input) input (logicalFile opts.bounds) bounds opts.objects opts.bitwidth).map (fun p => (p.text, []))
        match result with
        | .error d => emitDiagnostic json d
        | .ok result =>
          try
            writeOutput opts.output result.1
            for w in result.2 do
              (← IO.getStderr).putStrLn (if json then (BehavioralSource.warningJson w).compress
                else BehavioralSource.warningText w)
            return 0
          catch _ => emitDiagnostic json {
            code := "io.write", phase := "io", category := .operational, file := logicalFile opts.output
            message := "cannot write output" }

end ClaferCompiler.Driver
