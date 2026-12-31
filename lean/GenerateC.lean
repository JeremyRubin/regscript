import RegScript.Verifier.Programs.Batch
import RegScript.Verifier.Programs.Extensions
import RegScript.Verifier.Programs.ExtensionOps
import RegScript.BlockPrograms
import RegScript.CellPrograms
import RegScript.ChargePrograms
import RegScript.CompactProgram
import RegScript.CopyPrograms
import RegScript.CursorPrograms
import RegScript.DequeOps
import RegScript.DequePrograms
import RegScript.EntropyPrograms
import RegScript.EntryPrograms
import RegScript.FsePrograms
import RegScript.HashPricing
import RegScript.Verifier.Programs.Hash
import RegScript.HeaderProgram
import RegScript.HighBit
import RegScript.LiteralPrograms
import RegScript.MemoryPrograms
import RegScript.OperandPrograms
import RegScript.OutputPrograms
import RegScript.Verifier.Programs.Policy
import RegScript.ReaderPrinter
import RegScript.Verifier.Programs.Reader
import RegScript.Verifier.Programs.Reduction
import RegScript.Verifier.Programs.Stack
import RegScript.Verifier.Programs.Value
import RegScript.Verifier.Printer
import RegScript.Verifier.Programs.Walk
import RegScript.WordBits
import RegScript.WordPrograms
import RegScript.Verifier.Programs.Workspace

open RegScript.RestrictedC

/-- Consume each named region once, preserving everything outside it. -/
private def generate (path : String) (regions : List (String × String)) :
    IO (Option (String × String)) := do
  let source ← IO.FS.readFile path
  let mut pending := regions
  let mut active : Option String := none
  let mut lines := #[]
  for line in source.splitOn "\n" do
    if line.contains "/* BEGIN Lean:" then
      let some (name, body) := pending.find? (fun (n, _) => line == s!"/* BEGIN Lean: {n} */")
        | throw <| IO.userError s!"Unexpected or duplicate marker in {path} at {line}"
      unless active.isNone do throw <| IO.userError s!"Nested Lean markers in {path}"
      pending := pending.erase (name, body)
      active := some name
      lines := (lines.push line).push body
    else if line.contains "/* END Lean:" then
      unless active.any (fun n => line == s!"/* END Lean: {n} */") do
        throw <| IO.userError s!"Unmatched marker in {path} at {line}"
      active := none
      lines := lines.push line
    else if active.isNone then
      lines := lines.push line
  unless pending.isEmpty && active.isNone do
    throw <| IO.userError s!"Missing Lean marker in {path}"
  let result := String.intercalate "\n" lines.toList
  return if result == source then none else some (path, result)

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do
    throw <| IO.userError "Usage: lake exe generate_c [--check]"
  let files := [
    ("../interpreter/internal.h", [("units", unitsC), ("debit", debitC)] ++
      Verifier.regions Verifier.ProgramReader.programs),
    ("../interpreter/scan.h", Verifier.regions [Verifier.Walk.startWalk, Verifier.Walk.walk,
      Verifier.Batch.scanDequeRoutine, Verifier.Batch.directory.layout]),
    ("../interpreter/pages.c", Verifier.regions [Verifier.Batch.pageRead, Verifier.Batch.scanDecoded]),
    ("../interpreter/extensions.c", [("initial_states", Verifier.Extended.table)] ++
      Verifier.regions Verifier.ExtensionOps.programs),
    ("../interpreter/verify.c", (Verifier.Walk.sourcePrograms.filter
        (fun p => p.name != "start_walk" && p.name != "walk")).map Verifier.Extended.region ++
      Verifier.regions (Verifier.Batch.sourcePrograms.filter
        (fun p => !["scan_deque_routine", "deque_layout", "rs_page_read", "rs_scan_decoded"].contains p.name)) ++
      [("skip_literal", skipLiteralC), ("charge_repeat", chargeRepeatC)]),
    ("../interpreter/workspace.c", Verifier.regions Verifier.Workspace.programs),
    ("../interpreter/memory.c", Verifier.regions Verifier.Stack.programs ++ [
      ("rs_take", rsTakeC), ("rs_byte", rsByteC), ("rs_uleb32", uleb32C), ("rs_compact", rsCompactC),
      ("read_cell", readCellC),
      ("rs_source", rsSourceC), ("rs_operand", rsOperandC), ("write_cell", writeCellC),
      ("rs_write_value", rsWriteValueC), ("append_segment", appendSegmentC),
      ("rs_segments", rsSegmentsC),
      ("rs_segment_list", rsSegmentListC),
      ("deque_index", dequeIndexC), ("deque_slot", dequeSlotC), ("deque_value", dequeValueC),
      ("deque_store", dequeStoreC), ("deque_push", dequePushC), ("deque_pop", dequePopC),
      ("rs_deque_peek", rsDequePeekC), ("deque_read", dequeReadC), ("deque_source", dequeSourceC),
      ("deque_age", dequeAgeC), ("rs_deque_op", rsDequeOpC)]),
    ("../interpreter/values.c", Verifier.regions Verifier.Value.programs),
    ("../interpreter/policy.c", Verifier.regions Verifier.Policy.programs),
    ("../interpreter/packed.h", Verifier.regions [Verifier.Walk.rsDirectoryHeader, Verifier.Batch.directory.ranges] ++
      Verifier.regions Verifier.Value.headerPrograms ++
      Verifier.regions Verifier.Policy.headerPrograms ++ Verifier.regions Verifier.Reduction.programs),
    ("../interpreter/hash.c", Pricing.regions ++ Verifier.Hash.programs.map Verifier.ExtensionOps.hashRegion),
    ("../p2mr-program-compression/z16.c", [
      ("take", zstdTakeC), ("le16", le16C), ("le32", le32C), ("floor_log2", floorLog2C),
      ("start_bits", startBitsC), ("look", lookC), ("field", fieldC), ("read_field", readFieldC),
      ("build_fse", buildFseC), ("read_fse", readFseC), ("read_weights", readWeightsC),
      ("read_huffman", readHuffmanC), ("read_literals", readLiteralsC), ("smaller", smallerC),
      ("copy_literals", copyLiteralsC), ("page_slot", pageSlotC), ("destination", destinationC),
      ("advance", advanceC), ("emit_literals", emitLiteralsC), ("copy_ends", copyEndsC),
      ("copy_match", copyMatchC), ("emit_paged_match", emitPagedMatchC),
      ("sequence_arrays", sequenceArraysC), ("sequence_table", sequenceTableC),
      ("resolve_offset", resolveOffsetC), ("compressed_block", compressedBlockC),
      ("read_prefix", readPrefixC), ("z16_size", z16SizeC), ("decode", decodeC),
      ("z16_decode", z16DecodeC), ("z16_decode_p2", z16DecodeP2C), ("z16_plan", z16PlanC)])]
  let changes ← files.filterMapM fun (path, regions) => generate path regions
  for (path, result) in changes do
    if args == ["--check"] then
      throw <| IO.userError s!"Stale generated C in {path}. Run lake exe generate_c"
    IO.FS.writeFile path result
