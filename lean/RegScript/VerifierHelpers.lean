import Lean.Util.CollectAxioms
import RegScript.CSource.Clang.Import
import RegScript.BankSource
import RegScript.BankStorageSource
import RegScript.CSourceBankStorage
import RegScript.CSourceCompute
import RegScript.CSourceMemoryLayout
import RegScript.CSourcePolicyRead
import RegScript.CSourceReaderCore
import RegScript.CSourceSighash
import RegScript.CSourceWrite
import RegScript.Deque
import RegScript.Header

/-! These helpers have domain-specific generators. Reconstruct typed
verifier programs from C and project them back to the exact inputs
of the individual source proofs. -/
namespace RegScript.CSource.Clang.Helpers

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def reader := cPrograms! "verify.c" ["skip_literal", "charge_repeat", "units", "debit"]

def memory := cPrograms! "memory.c" [
  "rs_take", "rs_byte", "rs_uleb32", "rs_compact", "cell_is_resident", "read_cell",
  "rs_source", "rs_operand", "write_cell", "push", "rs_write_value", "append_segment",
  "rs_segments", "rs_select_site"]

def banks := cPrograms! "memory.c" [
  "deque_index", "deque_slot", "deque_value", "deque_store", "deque_push", "deque_pop",
  "rs_deque_peek", "deque_read", "deque_source", "deque_age", "rs_deque_op"]

def pricing := cPrograms! "hash.c" [
  "blocks", "vector_work", "chain_work", "declared_chain_work",
  "path_blocks", "path_work", "declared_path_work"]

def imports := reader ++ memory ++ banks ++ pricing

def checked : List Tree :=
  [PolicyRead.importedLiteral,Charge.importedChargeRepeat,Charge.importedUnits,Charge.importedDebit,
   Reader.importedTake,Reader.importedByte,Header.importedUleb,PolicyRead.importedCompact,
   CellWrite.importedResident,CellWrite.importedRead,MemoryServices.importedSource,
   MemoryServices.importedOperand,CellWrite.importedWrite,MemoryServices.importedPush,
   MemoryServices.importedWrite,MemoryServices.importedAppend,MemoryServices.importedSegments,
   Sighash.importedSelect,Deque.importedIndex,DeclaredBanks.importedSlot,DeclaredBanks.importedValue,
   DeclaredBanks.importedStore,DeclaredBanks.importedPush,DeclaredBanks.importedPop,
   DeclaredBanks.importedPeek,MemoryServices.importedRead,MemoryServices.importedSelector,
   DeclaredBankOps.importedAge,DeclaredBankOps.importedOp,Compute.source.blocks,Compute.source.vector,
   Compute.source.chain,Compute.source.declaredChain,Compute.source.pathBlocks,Compute.source.path,
   Compute.source.declaredPath]

theorem recovered : (imports.map Imported.program).map (fun p => p.tree false) = checked := by
  have original : imports.map Imported.source = checked := rfl
  rw [← original,List.map_map]
  apply List.map_congr_left
  intro body _
  exact body.projected.symm

open Lean in
run_cmd do
  for ax in ← collectAxioms ``recovered do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in verifier helper recovery"

end RegScript.CSource.Clang.Helpers
