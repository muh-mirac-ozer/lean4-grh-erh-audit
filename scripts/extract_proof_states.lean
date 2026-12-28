import Lean

open Lean Elab

/-!
Extract per-tactic `Goal Before / Tactic / Goal After` traces from a Lean 4 file
using `Lean.Elab.InfoTree`, outputting JSON.

Usage (from inside a Lake project):
  lake env lean --run /path/to/extract_proof_states.lean <file.lean> <out.json> [moduleName]
-/

private def ppGoals (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) :
    IO (List String) := do
  let ctx' := { ctx with mctx := mctx }
  let mut out : List String := []
  for g in goals do
    try
      let fmt ← ctx'.runMetaM {} do
        Meta.ppGoal g
      out := out.concat (fmt.pretty 120)
    catch e =>
      out := out.concat s!"<ppGoal error: {e}>"
  return out

private structure TraceEntry where
  lineStart   : Nat
  colStart    : Nat
  lineEnd     : Nat
  colEnd      : Nat
  tacticKind  : String
  tacticCode  : String
  goalsBefore : List String
  goalsAfter  : List String
  deriving ToJson

private def isInterestingTactic (stx : Syntax) : Bool :=
  match stx.getRange? (canonicalOnly := true) with
  | none => false
  | some _ =>
    let k := stx.getKind.toString
    -- Skip structural wrappers like `tacticSeq`, `tacticSeq1Indented`, `null`, etc.
    k != "null" &&
    k != "Lean.Parser.Tactic.tacticSeq" &&
    k != "Lean.Parser.Tactic.tacticSeq1Indented" &&
    k != "Lean.Parser.Tactic.tacticSeqBracketed" &&
    k != "Lean.Parser.Term.byTactic" &&
    k != "Lean.Parser.Term.byTactic'"

private partial def collectFromTree
    (input : String)
    (fileMap : FileMap)
    (ctx? : Option ContextInfo)
    (t : InfoTree)
    (acc : Array TraceEntry) : IO (Array TraceEntry) := do
  match t with
  | .context pctx child =>
    collectFromTree input fileMap (pctx.mergeIntoOuter? ctx?) child acc
  | .hole _ =>
    return acc
  | .node info children =>
    let mut out := acc
    if let (.ofTacticInfo ti, some ctx) := (info, ctx?) then
      if isInterestingTactic ti.stx then
        if let some range := ti.stx.getRange? (canonicalOnly := true) then
          let pStart := fileMap.toPosition range.start
          let pEnd := fileMap.toPosition range.stop
          let code := (String.Pos.Raw.extract input range.start range.stop).trimAscii.toString
          if !code.isEmpty && code.length ≤ 400 then
            let gb ← ppGoals ctx ti.mctxBefore ti.goalsBefore
            let ga ← ppGoals ctx ti.mctxAfter ti.goalsAfter
            out := out.push {
              lineStart := pStart.line
              colStart := pStart.column
              lineEnd := pEnd.line
              colEnd := pEnd.column
              tacticKind := ti.stx.getKind.toString
              tacticCode := code
              goalsBefore := gb
              goalsAfter := ga
            }
    for ch in children do
      out ← collectFromTree input fileMap ctx? ch out
    return out

private def inferModuleName (filePath : String) : Name :=
  let p := filePath.replace "\\" "/"
  let stripped :=
    if p.startsWith "src/" then p.drop 4
    else if p.startsWith "./src/" then p.drop 6
    else
      let parts := p.splitOn "/src/"
      if parts.length >= 2 then parts.getLast! else p
  let noExt := if stripped.endsWith ".lean" then stripped.dropEnd 5 else stripped
  let segs := (noExt.toString.splitOn "/").filter (· != "")
  segs.foldl (fun acc s => Name.mkStr acc s) Name.anonymous

unsafe def main (args : List String) : IO Unit := do
  match args with
  | filePath :: outPath :: rest =>
    let t0 ← IO.monoMsNow
    let modName :=
      match rest with
      | m :: _ => m.toName
      | [] => inferModuleName filePath
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let input ← IO.FS.readFile filePath
    let inputCtx := Parser.mkInputContext input filePath
    let (header, parserState, messages) ← Parser.parseHeader inputCtx
    let opts : Options := Options.empty
      |>.setBool `autoImplicit false
      |>.setBool `relaxedAutoImplicit false
      |>.setBool `pp.unicode.fun true
      |>.set `maxSynthPendingDepth (3 : Nat)
      |>.set `maxHeartbeats (200000 : Nat)
    let (env, messages) ← processHeader header opts messages inputCtx (mainModule := modName)
    let mut cmdState := Command.mkState env messages opts
    cmdState := { cmdState with infoState := { cmdState.infoState with enabled := true } }
    let s ← IO.processCommands inputCtx parserState cmdState
    let trees := s.commandState.infoState.trees.toArray
    let mut rawEntries : Array TraceEntry := #[]
    for tr in trees do
      rawEntries ← collectFromTree input inputCtx.fileMap none tr rawEntries
    -- Deduplicate entries with identical (lineStart, colStart, lineEnd, colEnd, tacticCode)
    let mut seen : Std.HashSet String := {}
    let mut entries : Array TraceEntry := #[]
    for e in rawEntries do
      let key := s!"{e.lineStart}:{e.colStart}-{e.lineEnd}:{e.colEnd}|{e.tacticCode}"
      if !seen.contains key then
        seen := seen.insert key
        entries := entries.push e
    -- Sort by (lineStart, colStart)
    let sorted := entries.qsort fun a b =>
      if a.lineStart != b.lineStart then a.lineStart < b.lineStart
      else a.colStart < b.colStart
    let errs := s.commandState.messages.toList.filter (·.severity == .error)
    let errMsgs ← errs.mapM (·.toString)
    let elapsedMs := (← IO.monoMsNow) - t0
    let payload : Json := Json.mkObj [
      ("file", toJson filePath),
      ("module", toJson modName.toString),
      ("elapsed_ms", toJson elapsedMs),
      ("info_tree_count", toJson trees.size),
      ("error_count", toJson errMsgs.length),
      ("errors", toJson errMsgs),
      ("tactic_count", toJson sorted.size),
      ("traces", toJson sorted)
    ]
    if let some parent := System.FilePath.mk outPath |>.parent then
      IO.FS.createDirAll parent
    IO.FS.writeFile outPath payload.pretty
    IO.println s!"OK file={filePath} module={modName} trees={trees.size} tactics={sorted.size} errors={errMsgs.length} elapsed_ms={elapsedMs}"
  | _ =>
    IO.eprintln "Usage: extract_proof_states.lean <file.lean> <out.json> [moduleName]"
    IO.Process.exit 1
