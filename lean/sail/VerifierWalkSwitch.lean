import VerifierWalk
import WalkShared

/-! Link the base operand paths of rs_walk_step to the release scanner. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem base_call : WalkBatch.BaseCall code (walkStart+482) baseSite := by
  constructor
  · intro op w; rw [Indexed.replay_eq]; rfl
  · rw [Indexed.direct_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_scan_exit : WalkBatch.ScanExit text walkStart := by
  exact ⟨walk_headers.image, walk_resume, walk_pop, walk_loop_code.outcome,
    walk_loop_code.returnStatus⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_constants {domain : Nat → Prop} {v : Registers} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m)
    (stack : dataAddress+rodata.length ≤ v 2-4016 ∨ v 2 ≤ dataAddress)
    (cursor : dataAddress+rodata.length ≤ v 12+16 ∨ v 12+24 ≤ dataAddress) :
    WalkBatch.Constants domain v dataAddress rodata m :=
  ⟨rom, by decide +kernel, stack, cursor⟩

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
  · intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl
  · intro op w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem walk_shared : WalkBatch.Shared text rodata dataAddress walkStart baseSite :=
  ⟨base_scan, walk_scan_exit, base_call, by intro w; rw [show loadLinked text 0 = code from rfl, Indexed.replay_eq]; rfl⟩

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
