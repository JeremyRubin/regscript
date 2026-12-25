import VerifierWalk
import WalkShared
import WalkReduction
import WalkEqualScan
import WalkHashScan

/-! Link the base operand paths of walk_step to the release scanner. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem ordinary_base_call : WalkBatch.BaseCall code (walkStart+192) baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem packed_base_call : WalkBatch.BaseCall code (walkStart+459) baseSite := by
  constructor
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_scan_exit : WalkBatch.ScanExit text walkStart := by
  refine ⟨walk_packed.image, walk_resume, walk_pop, ?_, ?_, ?_, ?_⟩
  · intro w; rfl
  · intro w; rfl
  · intro op w; rfl
  · intro w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_constants {domain : Nat → Prop} {v : Registers} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m)
    (stack : dataAddress+rodata.length ≤ v 2-256 ∨ v 2 ≤ dataAddress)
    (cursor : dataAddress+rodata.length ≤ v 12+16 ∨ v 12+24 ≤ dataAddress) :
    WalkBatch.Constants domain v dataAddress rodata m :=
  ⟨rom, by decide +kernel, stack, cursor⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_ordinary : WalkBatch.Ordinary text rodata dataAddress walkStart baseSite :=
  ⟨base_scan, walk_scan_exit, fun _ => rfl, ordinary_base_call⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_operand_table {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) :
    WalkBatch.OperandTable domain walkStart m :=
  WalkBatch.OperandTable.of_rodata rom (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_operand_switch :
    WalkBatch.OperandSwitch text rodata dataAddress walkStart := by
  refine ⟨?_, ?_, ?_, walk_operand_table⟩
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_shared : WalkBatch.Shared text rodata dataAddress walkStart baseSite :=
  ⟨base_scan, walk_scan_exit, packed_base_call, fun _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_take : WalkBatch.TailTake text walkStart baseSite.take := by
  refine ⟨walk_scan_exit, base_scan.take, ?_, ?_⟩
  · intro op w; rfl
  · decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_digits : WalkBatch.Digits text walkStart baseSite.take :=
  ⟨walk_take, fun _ _ => rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_reduction :
    WalkBatch.Reduction text walkStart baseSite.byte baseSite.take := by
  refine ⟨base_scan.byte, base_scan.take, walk_scan_exit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_equal : WalkBatch.Equality.Reader text walkStart (walkStart+982)
    baseSite.byte baseSite.take := by
  refine ⟨?_, base_scan.byte, base_scan.take, walk_scan_exit⟩
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro op w; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_hash : WalkBatch.Hash.Reader text walkStart (walkStart+831)
    baseSite.byte baseSite.take := by
  refine ⟨?_, base_scan.byte, walk_take⟩
  constructor
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · intro op w; rfl
  · decide +kernel
  · intro w; rfl
  · intro op w; rfl
  · intro op w; rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
