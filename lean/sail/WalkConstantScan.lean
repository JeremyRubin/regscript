import WalkConstantLiteral
import WalkSpecial

/-! The retired family 2 escape succeeds as soon as it is encountered. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Constant

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}
variable {policy byte policyCompact policyTake addr pos : Nat} {bytes : List Nat} {wire : List UInt8}

private theorem opcode (family : b.toNat / 16 = 2) : Extensions.opcode b bs = none := by
  have empty : Extensions.opcode b [] = none :=
    (show ∀ j : Fin 256, let h := UInt8.ofFin j
      h.toNat / 16 = 2 → Extensions.opcode h [] = none by decide +kernel) b.toFin family
  unfold Extensions.opcode at empty ⊢
  split
  · rename_i op eq
    rw [eq] at empty
    contradiction
  simp [family]

theorem physical (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat)
    (family : b.toNat / 16 = 2) :
    ReleaseRange.physical Extensions.reader dir current depth b bs = activeFrame bs := by
  obtain ⟨_, c, d, e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  rw [ReleaseRange.physical, Extensions.reader, opcode family]
  simp only [Extensions.Packing.scan_constant family, activeFrame]
  by_cases marker : bs.headD 0 = 255
  · rw [if_pos marker, if_pos marker]; rfl
  rw [if_neg marker, if_neg marker]
  cases ok : ReleaseConstantFields.frame bs <;>
    simp [ReleaseControl.frame, family, c, d, e, branch, ok] <;> rfl

private theorem Reader.peek (r : Reader text start compact take)
    (sites : PolicySites text bytes addr start policy byte policyCompact policyTake) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (start+89) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m)
    (input : OperandReader (v 12) p len a bs) (ptr : w 5 = p)
    (next : w 6 = len-bs.length) (mode : w 8 = v 11) (scan : v 11 ≠ 0)
    (rd : w 12 = v 12) (last : w 7 = len) (marker : w 10 = 2)
    (rom : Constants domain v addr bytes m) :
    OperandStep text domain s v pc p len m (activeFrame bs) := by
  have test := r.code.empty w
  rw [next, last] at test
  cases bs with
  | nil =>
    rw [if_pos (by simp)] at test
    have empty := hit.then_tail r.leaf.toImage (by decide) test
    have last := empty.then_tail r.leaf.toImage (by decide) (r.code.truncated rv w)
    obtain ⟨u, abi, value, back⟩ := (frame.write 10 _ (by decide)).finish r.tail.exit_.pop
      r.leaf.toImage last (Restores.refl _) (fun _ _ _ => rfl)
    exact ⟨_, same, _, u, abi, value, back⟩
  | cons tag bs =>
    have := input.range
    have := input.remaining
    have active : len-(tag::bs).length < len := by simp only [List.length_cons] at *; omega
    rw [if_neg (by omega)] at test
    have first := hit.then_tail r.leaf.toImage (by decide) test
    have step : Link.AtPC text domain s (fuel+1+4)
        (if tag = 255 then start+170 else start+94) (Constant.peek rv w tag.toNat) a := by
      apply first.then_segment r.leaf.toImage (by decide)
      rw [r.code.peek, ptr, next,
        show rv.plus p (len-(tag::bs).length) = p+(len-(tag::bs).length)
          from Nat.mod_eq_of_lt (by omega),
        show rv.plus (p+(len-(tag::bs).length)) 0 = p+(len-(tag::bs).length)
          from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun i lo hi => h.program i (by omega) (by omega)) input.head ?_
      dsimp only
      have iff : tag.toNat = rv.plus 0 255 ↔ tag = 255 := by
        change tag.toNat = (255 : UInt8).toNat ↔ _
        exact UInt8.toNat_inj
      by_cases eq : tag = 255
      · rw [if_pos (iff.mpr eq), if_pos eq]; exact Link.Reaches.tail _ _ _ _
      rw [if_neg (mt iff.mp eq), if_neg eq]; exact Link.Reaches.tail _ _ _ _
    have live (op : Alu) : Frame domain v pc (Constant.peek op w tag.toNat) a := by
      unfold Constant.peek
      iterate 3 refine Frame.write ?_ _ _ (by decide)
      exact frame
    by_cases escape : tag = 255
    · subst tag
      rw [if_pos rfl] at step
      have done := r.tail.exit_.finish step (live rv)
      change Status text domain s v pc a (w 10) at done
      rw [marker] at done
      exact ⟨_, same, done⟩
    rw [if_neg escape] at step
    rw [show activeFrame (tag::bs) = ReleaseConstantFields.frame (tag::bs) from by
      simp [activeFrame, escape]]
    exact r.literal sites h step (live rv) same input rd (mode ▸ scan : w 8 ≠ 0) escape rom

theorem Reader.scan (r : Reader text start compact take)
    (headers : Headers text bytes addr start) (sites : PolicySites text bytes addr start policy byte policyCompact policyTake)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 2)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical Extensions.reader dir current depth b bs) := by
  obtain ⟨repeat_, _⟩ := no_control (b := b) (by rw [family]; decide)
  have ext := no_extended (b := b) (by rw [family]; decide) (no_cf (by rw [family]; decide))
  have route : handler b = 89 := by rw [handler, if_neg repeat_, if_neg ext, family]; rfl
  have normal : Pending b := by unfold Pending; rw [route]; decide
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input scan normal
    ⟨rom.toRodata, rom.protectedTable⟩
  rw [route] at hit
  have mode := (keep.fields h repeat_ ext).1
  have large : ¬ hi b < 2 := by
    rw [hi, show rv.right b.toNat 4 = b.toNat / 16 from Nat.shiftRight_eq_div_pow _ 4, family]
    decide
  unfold fetched prepared at keep
  rw [if_neg repeat_, if_neg ext, if_neg large] at keep
  rw [physical dir current depth family]
  have pos : len-(b::bs).length+1 = len-bs.length := by
    have rem := input.remaining
    rw [List.length_cons] at rem ⊢
    omega
  exact r.peek sites h hit frame h.consumedOutside (h.afterHeader input)
    (keep 5 (by decide) (by omega) (by omega))
    ((keep 6 (by decide) (by omega) (by omega)).trans pos)
    mode scan
    (keep 12 (by decide) (by omega) (by omega))
    (keep 7 (by decide) (by omega) (by omega))
    (keep 10 (by decide) (by omega) (by omega)) rom

theorem Reader.preflight (r : Reader text start compact take)
    (headers : Headers text bytes addr start) (sites : PolicySites text bytes addr start policy byte policyCompact policyTake)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 2)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-4016 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical Extensions.reader dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact r.scan headers sites entry ram h input scan rom family dir current _

end Constant

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
