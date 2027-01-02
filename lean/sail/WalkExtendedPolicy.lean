import WalkExtendedReader

/-! TAPBRANCH is the only family b operation routed to the extension reader. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

open Extensions

theorem Reader.policy (r : Reader text start ext byte take)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (hit : Link.AtPC text domain s fuel (start+258) w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (reader : w 9 = v 12) (dst : w 13 = lo b) (mode : w 8 = v 11)
    (scan : v 11 ≠ 0) (family : b.toNat/16 = 11) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical Extensions.reader dir current depth b (0x32::bs)) := by
  have setup := r.common.policy rv w
  have first := hit.then_tail r.exit_.image (by decide) setup
  have held : Frame domain v pc (policyArgs rv w) a := by
    unfold policyArgs
    iterate 2 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have rd : rv.plus (w 9) 0 = v 12 := by
    rw [reader]; exact Nat.mod_eq_of_lt (h.fits 12)
  have small : b.toNat%16 < 2^64 := by omega
  obtain ⟨_, _, _, _, live, out, _, done⟩ :=
    r.dispatch (kind := 0x32) r.route first held h input same rd rfl
      (dst.trans (lo_eq b)) small mode scan (.inr (.inr rfl))
  have found : opcode b (0x32::bs) = some .tapBranch :=
    (show ∀ j : Fin 256, let x := UInt8.ofFin j
      x.toNat / 16 = 11 → opcode x [0x32] = some .tapBranch by decide +kernel) b.toFin family
  rw [physical dir current depth found]
  exact r.tap r.simple done live out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
