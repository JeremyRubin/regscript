import WalkExtendedPolicy
import WalkExtendedStream

/-! Connect all four direct scans to the active grammar. Family-b
extensions use the separate selector call after reading the kind. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

open Extensions

private theorem directOpcode (op : extended b) :
    opcode b bs =
      some (if hi b = 6 then .join else if hi b = 1 then .stream
        else if b = 0xcf then .loadPath else .trim) := by
  have eq : opcode b [] =
      some (if hi b = 6 then .join else if hi b = 1 then .stream
        else if b = 0xcf then .loadPath else .trim) :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      extended x → opcode x [] =
        some (if hi x = 6 then .join else if hi x = 1 then .stream
          else if x = 0xcf then .loadPath else .trim) by decide +kernel) b.toFin op
  rw [← eq]
  have other : b.toNat/16 ≠ 11 ∧ b.toNat/16 ≠ 13 :=
    (show ∀ i : Fin 256, let x := UInt8.ofFin i
      extended x → x.toNat/16 ≠ 11 ∧ x.toNat/16 ≠ 13 by decide +kernel) b.toFin op
  unfold opcode
  simp only [other.1, other.2, ↓reduceIte]

theorem Reader.scan {bytes : List Nat} {addr : Nat} (r : Reader text start ext byte take)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (headers : Headers text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m) (op : extended b) :
    OperandStep text domain s v pc p len m
      (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  have loop : b ≠ 0x50 := by rintro rfl; exact (by decide : ¬ extended 0x50) op
  have route : handler b = 149 := by rw [handler, if_neg loop, if_pos op]
  have normal : Pending b := by unfold Pending; rw [route]; decide
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input scan normal
    ⟨rom.toRodata, rom.protectedTable⟩
  rw [route] at hit
  obtain ⟨mode, rd, _, dst, _, tag⟩ := keep.extensionFields h op
  have first := hit.then_tail r.exit_.image (by decide) (r.common.direct rv w)
  have held : Frame domain v pc (directArgs rv w) (consumed v len b bs m) :=
    (frame.write 11 _ (by decide)).write 12 _ (by decide)
  have reader : rv.plus (w 12) 0 = v 12 := by
    rw [rd]; exact Nat.mod_eq_of_lt (h.fits 12)
  have selector : rv.plus (w 15) 0 = b.toNat := by
    rw [tag]; exact Nat.mod_eq_of_lt (by have := b.toNat_lt; omega)
  rw [lo_eq] at dst
  obtain ⟨_, _, _, _, live, _, _, done⟩ := r.dispatch r.route first held h (h.afterHeader input)
    h.consumedOutside reader selector dst (by omega) mode scan (.inl op)
  rw [physical dir current depth (directOpcode op)]
  unfold destination at done
  by_cases join : hi b = 6
  · rw [if_pos join] at done ⊢
    exact r.join r.simple done live
  rw [if_neg join] at done ⊢
  by_cases stream : hi b = 1
  · rw [if_pos stream] at done ⊢
    exact r.streamScan r.stream done live
  rw [if_neg stream] at done ⊢
  by_cases path : b = 0xcf
  · rw [if_pos path] at done ⊢
    exact r.path r.simple done live
  have trim : b = 0x5f := by unfold extended at op; grind
  rw [if_neg path, if_pos trim] at done
  rw [if_neg path]
  exact r.trim r.simple done live

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
