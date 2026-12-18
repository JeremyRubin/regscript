import RegScript.ReaderPrinter
import RegScript.HighBit
import RegScript.CursorPrograms
import RegScript.WordPrograms
import RegScript.CopyPrograms
import RegScript.HeaderProgram
import RegScript.WordBits
import RegScript.CompactProgram
import RegScript.ChargePrograms
import RegScript.FsePrograms
import RegScript.HashPricing
import RegScript.EntryPrograms
import RegScript.OperandPrograms
import RegScript.DequePrograms
import RegScript.EntropyPrograms
import RegScript.LiteralPrograms
import RegScript.DequeOps
import RegScript.OutputPrograms
import RegScript.BlockPrograms
import RegScript.VerifierPrinter
import RegScript.WorkspacePrograms
import RegScript.HashPrograms
import RegScript.ValuePrograms
import RegScript.RoutinePrograms
import RegScript.PolicyPrograms
import RegScript.StackPrograms
import RegScript.MemoryPrograms
import RegScript.CellPrograms
import RegScript.BatchPrograms
import RegScript.WalkPrograms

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
    ("../interpreter/deque_program.inc", Verifier.regions Verifier.Batch.programs),
    ("../interpreter/policy.c", Verifier.regions Verifier.Policy.programs),
    ("../interpreter/routines.inc", Verifier.regions Verifier.Routine.programs),
    ("../interpreter/values.c", Verifier.regions Verifier.Value.programs),
    ("../interpreter/workspace.c", Verifier.regions Verifier.Workspace.programs),
    ("../interpreter/deques.inc", [("deque_index", dequeIndexC),
      ("deque_slot", dequeSlotC),
      ("deque_value", dequeValueC),
      ("deque_store", dequeStoreC),
      ("deque_push", dequePushC),
      ("deque_pop", dequePopC),
      ("rs_deque_peek", rsDequePeekC),
      ("deque_read", dequeReadC),
      ("deque_source", dequeSourceC),
      ("deque_age", dequeAgeC),
      ("rs_deque_op", rsDequeOpC)]),
    ("../interpreter/hash.c", Verifier.regions Verifier.Hash.programs ++
      Pricing.regions),
    ("../p2mr-program-compression/z16.c", [
      ("take", zstdTakeC), ("le16", le16C), ("le32", le32C), ("floor_log2", floorLog2C),
      ("start_bits", startBitsC), ("look", lookC), ("field", fieldC), ("read_field", readFieldC),
      ("smaller", smallerC), ("page_slot", pageSlotC),
      ("copy_ends", copyEndsC), ("copy_match", copyMatchC), ("resolve_offset", resolveOffsetC),
      ("build_fse", buildFseC), ("read_fse", readFseC),
      ("read_prefix", readPrefixC), ("z16_size", z16SizeC), ("z16_decode", z16DecodeC),
      ("z16_decode_p2", z16DecodeP2C), ("z16_plan", z16PlanC),
      ("read_weights", readWeightsC), ("read_huffman", readHuffmanC),
      ("read_literals", readLiteralsC), ("copy_literals", copyLiteralsC),
      ("destination", destinationC), ("advance", advanceC), ("emit_literals", emitLiteralsC),
      ("emit_paged_match", emitPagedMatchC), ("sequence_arrays", sequenceArraysC),
      ("sequence_table", sequenceTableC), ("compressed_block", compressedBlockC), ("decode", decodeC)]),
    ("../interpreter/memory.c", Verifier.regions Verifier.Stack.programs ++
      [
      ("rs_take", rsTakeC), ("rs_byte", rsByteC), ("rs_uleb32", uleb32C),
      ("rs_compact", rsCompactC),
      ("rs_select_site", rsSelectSiteC), ("rs_source", rsSourceC), ("rs_operand", rsOperandC),
      ("push", pushC), ("rs_write_value", rsWriteValueC),
      ("append_segment", appendSegmentC), ("rs_segments", rsSegmentsC),
      ("cell_is_resident", cellIsResidentC), ("read_cell", readCellC), ("write_cell", writeCellC)]),
    ("../interpreter/internal.h", [("units", unitsC), ("debit", debitC)]),
    ("../interpreter/verify.c", Verifier.regions Verifier.Walk.programs ++
      [("skip_literal", skipLiteralC), ("charge_repeat", chargeRepeatC)])]
  let changes ← files.filterMapM fun (path, regions) => generate path regions
  for (path, result) in changes do
    if args == ["--check"] then
      throw <| IO.userError s!"Stale generated C in {path}. Run lake exe generate_c"
    IO.FS.writeFile path result
