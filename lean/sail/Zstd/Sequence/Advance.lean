import VerifierFetch
import Zstd.Sequence.AdvanceVerifier
import Zstd.Sequence.AdvanceRun

/-! For resident output the callback at offset 160 is null. The
    helper therefore writes just the new position. The caller charges
    only the match length against the remaining match room. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {fuel pos count remaining room length left : Nat}

theorem zstdAdvance (hit : Link.AtPC text domain s fuel (ZstdPC.block+952) w m)
    (out : w 10 = w 8) (size : w 11 = count) (more : w 26 = remaining)
    (space : w 27 = room) (len : w 21 = length) (fits : w 8+160 < 2^64)
    (posMap : Mapped domain 4 (w 8+8)) (posRead : readLE m 4 (w 8+8) = pos)
    (callbackMap : Mapped domain 8 (w 8+160)) (callback : readLE m 8 (w 8+160) = 0)
    (small : pos+count < 2^31) (stack : w 2+40 < 2^64) (slot : Mapped domain 8 (w 2+40))
    (spill : readLE m 8 (w 2+40) = left) (apart : w 2+48 ≤ w 8+8 ∨ w 8+12 ≤ w 2+40)
    (enough : length ≤ room) (low : room < 2^31) :
    ∃ r, r 31 = left ∧ r 27 = room-length ∧ r 15 = 63 ∧
      (∀ i, i ∉ [1,6,11,12,15,27,31] → r i = w i) ∧
      Link.AtPC text domain s (fuel+12) (if remaining = 0 then ZstdPC.block+1480 else ZstdPC.block+958)
        r (storeLE m 4 (w 8+8) (pos+count)) :=
  zstd_sequence_advance.run verifier_image hit out size more space len fits posMap posRead
    callbackMap callback small stack slot spill apart enough low

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
