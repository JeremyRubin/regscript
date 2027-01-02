import Lean.Util.CollectAxioms
import RegScript.RVImage
import RegScript.RV.Verifier.BatchId
import RegScript.RV.Verifier.CompactResult
import RegScript.RV.Verifier.Extension
import RegScript.RV.Verifier.Null
import RegScript.RV.Verifier.OperandWord
import RegScript.RV.Verifier.PooledEntry
import RegScript.RV.Verifier.Schnorr
import RegScript.RV.Verifier.Take
import RegScript.RVLeaves
import RegScript.RVLinkedImages
import RegScript.RV.Load.Image
import RegScript.RV.Reserve.Image
import RegScript.RV.Reserve.Add
import RegScript.RV.Load.Parsed
import RegScript.RV.Load.Tree
import RegScript.RV.Tree.Header
import RegScript.RV.Tree.Nibble
import RegScript.RV.Load.Emit
import RegScript.RVSlot
import RegScript.RVUleb
import RegScript.RVReaderCompact
import RegScript.RVChargeMemory
import RegScript.RVPricing
import RegScript.RVZstd
import RegScript.RVZstdLog
import RegScript.RVZstdBits
import RegScript.RVOffsetMemory
import RegScript.RV.Copy.Wire
import RegScript.RV.Emit.Wire
import RegScript.RV.Emit.PagedWire
import RegScript.RV.Emit.Pair
import RegScript.RVAdvance
import RegScript.RVDestinationMemory
import RegScript.RV.Match.Early
import RegScript.RV.Match.Single
import RegScript.RV.Match.Native
import RegScript.RV.Match.Callback
import RegScript.RVPrefixMemory
import RegScript.RVLiteralMemory
import RegScript.RVSize
import RegScript.RVVector

/-! Keep the release import and the inventory together. This checks
that a theorem exists and audits its dependencies. Review the actual
statement for input bounds, memory assumptions and the specification. -/
open Lean RegScript.RV64

/-- Inspect the conclusion after stripping binders and reducing outer
lets, including the local machine name in the Zstd take theorem. -/
private partial def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | .letE _ _ value body _ => conclusion (body.instantiate1 value)
  | e => e

run_cmd do
  let env ← getEnv
  let entry := conclusion (← getConstInfo ``Verifier.drive_entry).type
  unless entry.isAppOf ``Verifier.Gate && (entry.find? fun e =>
      e.isAppOf ``Trace.drive && e.getAppArgs[0]?.any fun t =>
        t.isAppOf ``linked && t.getAppArgs[0]?.any (·.isConstOf ``Verifier.text)).isSome do
    throwError "missing execution from the linked verifier entry"
  for name in [``Verifier.extension_header, ``Verifier.extension_policy, ``Verifier.extension_txget,
      ``Verifier.extension_result, ``Verifier.timelock_markers] do
    let result := conclusion (← getConstInfo name).type
    unless (result.find? fun e => e.isAppOf ``runSegment &&
        e.getAppArgs[0]?.any (·.isConstOf ``Verifier.code)).isSome do
      throwError "missing linked walk-step execution in {name}"
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  -- Pin the byte-RAM results separately from the register transfers.
  for name in [``RegScript.RVOffset.drive_resolve, ``RegScript.RVOffset.drive_step] do
    let result := conclusion (← getConstInfo name).type
    unless (result.find? fun e => e.isAppOf ``Trace.drive &&
        e.getAppArgs[0]?.any fun t => t.isAppOf ``call3 &&
          t.getAppArgs[0]?.bind Expr.constName? == some ``resolveOffsetBytes).isSome do
      throwError "missing offset execution in {name}"
    unless (result.find? (·.isAppOf ``RegScript.RVOffset.Holds)).isSome do
      throwError "missing updated offset history in {name}"
  for name in [``RegScript.RVReadLiterals.drive_checked_header,
      ``RegScript.RVReadLiterals.drive_short, ``RegScript.RVReadLiterals.drive_flat,
      ``RegScript.RVReadLiterals.drive_flat_load, ``RegScript.RVReadLiterals.drive_coded_load,
      ``RegScript.RVReadLiterals.drive_tree_error, ``RegScript.RVReadLiterals.drive_reuse,
      ``RegScript.RVReadLiterals.drive_four, ``RegScript.RVReadLiterals.drive_reuse_load,
      ``RegScript.RVReadLiterals.drive_existing_load, ``RegScript.RVReadLiterals.drive_existing_pages] do
    let header := conclusion (← getConstInfo name).type
    unless (header.find? fun e => e.isAppOf ``Trace.drive &&
        e.getAppArgs[0]?.any fun t => t.isAppOf ``linked &&
          t.getAppArgs[0]?.bind Expr.constName? == some ``readLiteralsBytes).isSome do
      throwError "missing linked literal header execution in {name}"
    if name != ``RegScript.RVReadLiterals.drive_checked_header then
      unless (header.find? (·.isAppOf ``Returned)).isSome do
        throwError "missing linked literal return in {name}"
    if name == ``RegScript.RVReadLiterals.drive_four then
      for required in [``RegScript.Zstd.LiteralSource.load, ``RegScript.RVReadLiterals.FourLoaded] do
        unless (header.find? (·.isAppOf required)).isSome do
          throwError "missing {required} in {name}"
    if name == ``RegScript.RVReadLiterals.drive_reuse then
      unless (header.find? (·.isAppOf ``RegScript.RVReadLiterals.Reused)).isSome do
        throwError "missing reused stream in {name}"
    if name == ``RegScript.RVReadLiterals.drive_flat_load ||
        name == ``RegScript.RVReadLiterals.drive_reuse_load ||
        name == ``RegScript.RVReadLiterals.drive_existing_load then
      for required in [``RegScript.Zstd.LiteralSource.load, ``RegScript.RVEmitLiterals.Loaded,
          ``RegScript.RVCopyLiterals.PlainAt, ``RegScript.RVReadLiterals.LoaderWrites] do
        unless (header.find? (·.isAppOf required)).isSome do
          throwError "missing {required} in {name}"
    if name == ``RegScript.RVReadLiterals.drive_reuse_load ||
        name == ``RegScript.RVReadLiterals.drive_existing_load then
      unless (header.find? (·.isAppOf ``RegScript.RVEmitLiterals.EndStream)).isSome do
        throwError "missing end stream in {name}"
    if name == ``RegScript.RVReadLiterals.drive_coded_load then
      for required in [``RegScript.Zstd.LiteralSource.load, ``RegScript.Zstd.LiteralSource.loadPayload,
          ``RegScript.RVReadLiterals.CodedInput, ``RegScript.RVReadLiterals.payloadMemory] do
        unless (header.find? (·.isAppOf required)).isSome do
          throwError "missing {required} in {name}"
    if name == ``RegScript.RVReadLiterals.drive_tree_error then
      unless (header.find? (·.isAppOf ``RegScript.Zstd.LiteralSource.load)).isSome do
        throwError "missing parser rejection in {name}"
    if name == ``RegScript.RVReadLiterals.drive_checked_header then
      for width in [``RegScript.RestrictedC.LiteralProgram.rawBytes,
          ``RegScript.RestrictedC.LiteralProgram.compressedBytes] do
        unless (header.find? (·.isAppOf width)).isSome do
          throwError "missing {width} in literal header execution"
  let emitted := fun (run : Expr) => run.isAppOf ``Trace.drive &&
    run.getAppArgs[0]?.any fun t => t.isAppOf ``linked &&
      t.getAppArgs[0]?.bind Expr.constName? == some ``emitLiteralsBytes
  for (name, spec) in [
      (``RegScript.RVReadLiterals.drive_existing_pages, ``RegScript.Zstd.wireReadLiterals),
      (``RegScript.RVEmitLiterals.drive_paged, ``RegScript.Zstd.LiteralSource.copy),
      (``RegScript.RVEmitLiterals.drive_paged_wire, ``RegScript.Zstd.wireReadLiterals),
      (``RegScript.RVEmitLiterals.drive_plain, ``RegScript.Zstd.LiteralSource.read),
      (``RegScript.RVEmitLiterals.drive_repeated, ``RegScript.Zstd.LiteralSource.read),
      (``RegScript.RVEmitLiterals.drive_wire_plain, ``RegScript.Zstd.wireReadLiterals),
      (``RegScript.RVEmitLiterals.drive_wire_repeated, ``RegScript.Zstd.wireReadLiterals),
      (``RegScript.RVEmitLiterals.drive_wire_coded, ``RegScript.Zstd.wireReadLiterals),
      (``RegScript.RVEmitLiterals.drive_coded, ``RegScript.Zstd.LiteralSource.copy)] do
    let result := conclusion (← getConstInfo name).type
    let paired := name == ``RegScript.RVReadLiterals.drive_existing_pages
    let paged := paired || name == ``RegScript.RVEmitLiterals.drive_paged ||
      name == ``RegScript.RVEmitLiterals.drive_paged_wire
    let coded := name == ``RegScript.RVEmitLiterals.drive_coded ||
      name == ``RegScript.RVEmitLiterals.drive_wire_coded
    let dispatcher := if paged then ``RegScript.RVEmitLiterals.service else ``RegScript.RVEmitLiterals.serve
    unless (result.find? fun e =>
        if coded then emitted e
        else e.isAppOf dispatcher && e.getAppArgs.back?.any emitted).isSome do
      throwError "missing linked literal emission in {name}"
    let effects := if paged then
        [``Preserved, ``RegScript.RVEmitLiterals.PageState, ``RegScript.RVEmitLiterals.Stopped,
          ``RegScript.RVEmitLiterals.Unchanged, ``RegScript.RVPagedMatch.reported,
          ``RegScript.RVPagedMatch.pageData]
      else [``Returned, ``RegScript.RVCopyLiterals.Appended]
    let continuation := if paired then
        [``RegScript.Zstd.LiteralSource.load, ``RegScript.RVCopyLiterals.TableMemory,
          ``RegScript.RVCopyLiterals.PlainAt]
      else if !paged && spec == ``RegScript.Zstd.LiteralSource.copy then
        [``RegScript.RVCopyLiterals.TableMemory, ``RegScript.RVCopyLiterals.Remainder]
      else []
    for property in [``readLE, spec] ++ effects ++ continuation do
      unless (result.find? (·.isAppOf property)).isSome do
        throwError "missing {property} in {name}"
  for (name, spec) in [
      (``RegScript.RVCopyLiterals.drive_plain, ``RegScript.Zstd.LiteralSource.read),
      (``RegScript.RVCopyLiterals.drive_repeated, ``RegScript.Zstd.LiteralSource.read),
      (``RegScript.RVCopyLiterals.drive_wire_plain, ``RegScript.Zstd.wireReadLiterals),
      (``RegScript.RVCopyLiterals.drive_wire_repeated, ``RegScript.Zstd.wireReadLiterals),
      (``RegScript.RVCopyLiterals.drive_coded, ``RegScript.Zstd.LiteralSource.copy)] do
    let result := conclusion (← getConstInfo name).type
    let driven := fun (run : Expr) => run.isAppOf ``Trace.drive &&
      run.getAppArgs[0]?.any fun t => t.isAppOf ``linked &&
        t.getAppArgs[0]?.bind Expr.constName? == some ``copyLiteralsBytes
    unless (result.find? fun e =>
        if spec == ``RegScript.Zstd.LiteralSource.copy then driven e
        else e.isAppOf ``RegScript.RVCopyLiterals.serve && e.getAppArgs.back?.any driven).isSome do
      throwError "missing linked literal execution in {name}"
    let continuation := if spec == ``RegScript.Zstd.LiteralSource.copy then
        [``RegScript.RVCopyLiterals.TableMemory, ``RegScript.RVCopyLiterals.Remainder]
      else []
    for property in [``Returned, ``readLE, spec, ``RegScript.RVCopyLiterals.Appended] ++ continuation do
      unless (result.find? (·.isAppOf property)).isSome do
        throwError "missing {property} in {name}"
  for (name, spec) in [
      (``RegScript.RVCopyLiterals.drive_drain, ``RegScript.Zstd.LiteralSource.drain),
      (``RegScript.RVCopyLiterals.drive_wire_coded, ``RegScript.Zstd.wireReadLiterals)] do
    let result := conclusion (← getConstInfo name).type
    for property in [``RegScript.RVCopyLiterals.calls, spec,
        ``RegScript.RVCopyLiterals.Appended, ``readLE] do
      unless (result.find? (·.isAppOf property)).isSome do
        throwError "missing {property} in {name}"
  for (name, required) in [
      (``RegScript.RVPagedMatch.drive_stale, [``Returned, ``RegScript.RVDestination.post]),
      (``RegScript.RVPagedMatch.drive_first, [``RegScript.RVPagedMatch.CopyRequest,
        ``RegScript.RVPagedMatch.CopySafe, ``RegScript.RVPagedMatch.HostCopy]),
      (``RegScript.RVPagedMatch.drive_single, [``RegScript.RVPagedMatch.Copies,
        ``Returned, ``RegScript.Zstd.Physical.replay, ``storeLE]),
      (``RegScript.RVPagedMatch.drive_callback, [``RegScript.RVPagedMatch.Copies,
        ``RegScript.RVPagedMatch.VisitRequest, ``RegScript.RVPagedMatch.VisitorBytes,
        ``RegScript.Zstd.Physical.replay]),
      (``RegScript.RVPagedMatch.drive_match, [``RegScript.RVPagedMatch.Pieces,
        ``RegScript.RVPagedMatch.TableEffect,
        ``Returned, ``RegScript.RVDestination.Initial, ``RegScript.Zstd.Physical.replay,
        ``RegScript.LZ4Block.copyMatch]),
      (``RegScript.RVPagedMatch.drive_evicted, [``RegScript.RVPagedMatch.Pieces,
        ``RegScript.RVPagedMatch.TableEffect,
        ``RegScript.RVPagedMatch.completed, ``Returned, ``RegScript.RVDestination.post,
        ``RegScript.Zstd.available, ``RegScript.Zstd.Physical.replay]),
      (``RegScript.RVPagedMatch.drive_wire, [``RegScript.RVPagedMatch.Pieces,
        ``RegScript.RVPagedMatch.TableEffect,
        ``RegScript.Zstd.wireCopy, ``RegScript.RVPagedMatch.duePages,
        ``RegScript.RVPagedMatch.reported, ``Returned, ``RegScript.RVDestination.Initial,
        ``RegScript.Zstd.Physical.replay, ``RegScript.RVPagedMatch.Observer]),
      (``RegScript.RVPagedMatch.drive_host, [``RegScript.RVPagedMatch.serve,
        ``RegScript.Zstd.wireCopy, ``RegScript.RVPagedMatch.reported,
        ``RegScript.RVPagedMatch.pageData, ``Preserved, ``RegScript.RVPagedMatch.TableEffect,
        ``RegScript.RVDestination.Initial, ``RegScript.Zstd.Physical.replay,
        ``RegScript.RVPagedMatch.Observer]),
      (``RegScript.RVEmitLiterals.drive_pair, [``RegScript.RVPagedMatch.serve,
        ``RegScript.Zstd.Native.emit, ``RegScript.Zstd.Native.ownerCopy,
        ``RegScript.Zstd.LiteralSource.drain, ``RegScript.RVEmitLiterals.PageState,
        ``Preserved, ``RegScript.RVPagedMatch.OutputState, ``RegScript.RVPagedMatch.TableEffect,
        ``RegScript.Zstd.Physical.observed]),
      (``RegScript.RVPagedMatch.drive_native, [``RegScript.RVPagedMatch.serve,
        ``RegScript.Zstd.Native.ownerCopy, ``Preserved, ``RegScript.RVPagedMatch.OutputState,
        ``RegScript.RVPagedMatch.Respects,
        ``RegScript.RVPagedMatch.TableEffect, ``RegScript.Zstd.Physical.observed,
        ``RegScript.RVPagedMatch.frontier])] do
    let result := conclusion (← getConstInfo name).type
    if name == ``RegScript.RVEmitLiterals.drive_pair then
      unless (result.find? fun e => e.isAppOf ``RegScript.RVEmitLiterals.service &&
          e.getAppArgs.back?.any emitted).isSome do
        throwError "missing linked literal emission in {name}"
    let runner := [``RegScript.RVPagedMatch.Pieces, ``RegScript.RVPagedMatch.serve].find?
      required.contains
    let linkedMatch := fun (e : Expr) => e.isAppOf ``Trace.drive &&
      e.getAppArgs[0]?.any fun t => t.isAppOf ``linked &&
        t.getAppArgs[0]?.bind Expr.constName? == some ``emitPagedMatchBytes
    unless (result.find? fun e =>
        match runner with
        | some run => e.isAppOf run && e.getAppArgs.back?.any linkedMatch
        | none => linkedMatch e).isSome do
      throwError "missing linked match execution in {name}"
    for property in required do
      unless (result.find? (·.isAppOf property)).isSome do
        throwError "missing {property} in {name}"
  -- These are interior steps. Require their proofs without crediting
  -- them as additional linked entries or complete calls.
  for name in [``RegScript.RVReserve.drive_item, ``RegScript.RVReadLiterals.Fresh.drive_header,
      ``RegScript.RVReadLiterals.Fresh.drive_nibble] do
    let result := conclusion (← getConstInfo name).type
    unless (result.find? (·.isAppOf ``Trace.drive)).isSome do
      throwError "missing RAM execution in {name}"
  let steps := [``RegScript.RVReserve.evaluate_eq, ``RegScript.RVReserve.advance,
    ``RegScript.RVReserve.finish, ``RegScript.RVReserve.reject]
  let mut images := #[]
  let mut leaves : NameSet := {}
  let mut callers : NameSet := {}
  let mut firstCopy := false
  for mod in env.header.moduleNames do
    unless mod.toString.startsWith "RegScript.RV" do continue
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for decl in env.header.moduleData[idx]!.constants do
      let caller := mod == `RegScript.RVLinkedImages || mod == `RegScript.RV.Load.Image ||
        mod == `RegScript.RV.Reserve.Image
      if mod == `RegScript.RVImage || mod == `RegScript.RVLeaves || caller then
        if decl.isDefinition && decl.name.toString.endsWith "Bytes" then
          images := images.push (decl.name, caller)
      if !decl.isTheorem || isPrivateName decl.name then continue
      let .str _ name := decl.name | continue
      let transfer := decl.name == ``RegScript.RVPagedMatch.transfer_first
      unless transfer || steps.contains decl.name ||
          name.startsWith "call_" || name.startsWith "drive_" do continue
      for ax in ← collectAxioms decl.name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "unexpected axiom {ax} in {decl.name}"
      let some trace := (conclusion decl.type).find? fun e =>
        e.isAppOfArity ``Trace.matches 3 || e.isAppOfArity ``Trace.reaches 3
        | continue
      let #[machine, _, post] := trace.getAppArgs | continue
      let some image := machine.getAppArgs[0]?.bind Expr.constName? | continue
      if transfer then
        firstCopy := machine.isAppOf ``linked && image == ``emitPagedMatchBytes &&
          trace.isAppOf ``Trace.reaches && post.isAppOf ``RegScript.RVPagedMatch.CopyRequest
      else if machine.isAppOf ``linked then
        unless trace.isAppOf ``Trace.reaches && post.isAppOf ``Returned do
          throwError "missing linked return condition in {decl.name}"
        callers := callers.insert image
      else if [``call, ``call3, ``call4, ``call5].any machine.isAppOf then
        leaves := leaves.insert image
  unless firstCopy do throwError "missing linked match transfer to memcpy"
  if images.isEmpty then throwError "no RV64 images found"
  for (image, caller) in images do
    unless (if caller then callers else leaves).contains image do
      throwError "no public trace theorem for {image}"
