import ExecPolicyPairMemory
import VerifierOperandReader

/-! All three conversion opcodes fetch one span at offset 16.
  PACKCOMPACT skips the format byte entirely. UNPACK and PACK
  place it at offset 543 and reject any value above two. -/
namespace RegScript.RV64.SailProof.PolicyOp.Pack

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def byteArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 543)) 10 (op.plus (w 19) 0)

structure ReadCode (code : List Insn) (policy operand byte : Nat) : Prop where
  site : Pair.Site code policy operand (policy+237) 16
  compact : ∀ w, runSegment code rv 2 (policy+243) w =
    if w 18 ≠ 44 then .tail (address (policy+539)) (put w 10 44)
    else .tail (address (policy+245)) (put w 10 44)
  setup : ∀ op w, runSegment code op 4 (policy+539) w =
    runSegment code op 2 (policy+541) (byteArgs op w)
  read : Replay.callTarget code (policy+541) = some (address byte)
  valid : ∀ op w, runSegment code op 3 (policy+543) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (policy+855)) t else .tail (address (policy+546)) t
  format : ∀ w, runSegment code rv 3 (policy+546) w =
    .read 1 (rv.plus (w 2) 543) fun f =>
      let t := put (put w 12 f) 11 2
      if 2 < f then .tail (address (policy+855)) t else .tail (address (policy+549)) t
  unpack : ∀ w, runSegment code rv 2 (policy+549) w =
    if w 18 ≠ 45 then .tail (address (policy+752)) (put w 10 45)
    else .tail (address (policy+551)) (put w 10 45)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Pack
