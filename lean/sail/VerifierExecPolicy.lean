import ExecPolicyReserved
import RegScript.RV.Transfer
import RegScript.RV.Verifier.Indexed

/-! Bind the policy executor to its checked code and jump table. -/
namespace RegScript.RV64.SailProof

open Verifier

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_layout : PolicyOp.Layout code 5693 := by
  constructor <;> intro op w <;> simp only [Indexed.replay_eq] <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_exec_entry : PolicyOp.Entry code 5693 := by
  refine ⟨policy_layout, ?_, ?_⟩ <;> intro op w <;> simp only [Indexed.replay_eq] <;> rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem policy_unassigned {domain : Nat → Prop} {m : RAM}
    (rom : Link.Rodata domain dataAddress rodata m) (i : Fin 47)
    (retired : i.val = 30 ∨ i.val = 31) : PolicyOp.Target domain m 5693 i 886 := by
  rcases retired with h | h
  · have eq : i = ⟨30, by decide⟩ := Fin.ext h
    subst i
    exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)
  have eq : i = ⟨31, by decide⟩ := Fin.ext h
  subst i
  exact PolicyOp.Target.ofData rom (by decide +kernel) (by decide +kernel) (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
/-- The grouped ALU passes its local two-byte reader and the selected kind in a2. -/
theorem policy_alu_call (w : Registers) :
    let t := put (put (put w 11 (rv.plus (w 2) 8)) 10 (rv.plus (w 9) 0)) 13 (rv.plus (w 8) 0)
    runSegment code rv 5 (6819+73) w =
      .tail (address 5693) (put t 1 (address (6819+78))) := by
  have target : Replay.callTarget code (6819+76) = some (address 5693) := by
    rw [Indexed.direct_eq]; rfl
  dsimp only
  rw [← Replay.direct_call target]
  simp only [Indexed.replay_eq]
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
/-- After the unframed scalar guard, JOIN invokes the copy kernel with kind 21. -/
theorem policy_join_call (w : Registers) :
    let t := put (put (put (put w 12 21) 10 (rv.plus (w 8) 0))
      11 (rv.plus (w 18) 0)) 13 (rv.plus (w 9) 0)
    runSegment code rv 6 (7844+124) w =
      .tail (address 5693) (put t 1 (address (7844+130))) := by
  have target : Replay.callTarget code (7844+128) = some (address 5693) := by
    rw [Indexed.direct_eq]; rfl
  dsimp only
  rw [← Replay.direct_call target]
  simp only [Indexed.replay_eq]
  rfl

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
