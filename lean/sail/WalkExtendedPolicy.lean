import WalkExtendedReader

/-! Pass the selector already read by family b to the shared handler.
Only the first operand after the selector remains for TXGET inspection. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

open Extensions

private theorem policyOpcode (family : b.toNat/16 = 11) :
    opcode b bs =
      match bs.head? with
      | some 0x30 => some .txGet
      | some 0x32 => some .tapBranch
      | _ => none := by
  have empty : opcode b [] = none :=
    (show ∀ j : Fin 256, let x := UInt8.ofFin j
      x.toNat / 16 = 11 → opcode x [] = none by decide +kernel) b.toFin family
  unfold opcode at empty ⊢
  split
  · rename_i op eq
    rw [eq] at empty
    contradiction
  rw [if_pos family]
  split <;> split <;> first | rfl | grind

theorem Reader.policy (r : Reader text start ext byte take)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (hit : Link.AtPC text domain s fuel (start+249) w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (_machine : w 19 = v 10) (reader : w 18 = v 12)
    (selector : w 12 = kind.toNat) (dst : w 9 = lo b) (mode : w 8 = v 11)
    (scan : v 11 ≠ 0) (op : kind = 0x30 ∨ kind = 0x32) (family : b.toNat/16 = 11) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical Extensions.reader dir current depth b (kind::bs)) := by
  have setup := r.common.policy rv w
  have first := hit.then_tail r.exit_.image (by decide) setup
  have held : Frame domain v pc (policyArgs rv w) a := by
    unfold policyArgs
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact frame
  have rd : rv.plus (w 18) 0 = v 12 := by
    rw [reader]; exact Nat.mod_eq_of_lt (h.fits 12)
  have small : b.toNat%16 < 2^64 := by omega
  have dest : rv.plus (w 9) 0 = b.toNat%16 := by
    rw [dst, lo_eq]; exact Nat.mod_eq_of_lt small
  obtain ⟨_, _, _, _, live, out, done⟩ :=
    r.dispatch r.route first held h input same rd selector dest small mode scan (.inr op)
  rcases op with rfl | rfl
  · have found : opcode b (0x30::bs) = some .txGet := by rw [policyOpcode family]; rfl
    rw [physical dir current depth found]
    exact r.tx r.simple done live
  have found : opcode b (0x32::bs) = some .tapBranch := by rw [policyOpcode family]; rfl
  rw [physical dir current depth found]
  exact r.tap r.simple done live out

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
