import WalkConstantLiteral
import WalkConstantID
import WalkSpecial

/-! Connect both packed constant encodings to one preflight step. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Constant

variable {domain : Nat → Prop} {v w : Registers} {pc p len start compact take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b : UInt8}
variable {reader d addr pos : Nat} {bytes : List Nat} {wire : List UInt8}

private theorem Reader.peek (r : Reader text start compact take)
    (loop : LoopEntry text start reader) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (start+78) w a)
    (frame : Frame domain v pc w a) (same : Outside v a m)
    (input : OperandReader (v 12) p len a bs) (ptr : w 5 = p)
    (next : w 6 = len-bs.length) (mode : w 11 = v 11) (scan : v 11 ≠ 0)
    (rd : w 12 = v 12) (pos : w 16+1 = len-bs.length) (last : w 17 = len) :
    OperandStep text domain s v pc p len m (ReleaseConstantFields.frame bs) := by
  have test := r.code.empty w
  rw [next, last] at test
  cases bs with
  | nil =>
    rw [if_pos (by simp)] at test
    exact ⟨_, same, loop.reject (hit.then_tail r.leaf.toImage (by decide) test) frame⟩
  | cons tag bs =>
    have := input.range
    have := input.remaining
    have active : len-(tag::bs).length < len := by simp only [List.length_cons] at *; omega
    rw [if_neg (by omega)] at test
    have first := hit.then_tail r.leaf.toImage (by decide) test
    have step : Link.AtPC text domain s (fuel+1+4)
        (if tag = 255 then start+407 else start+83) (Constant.peek rv w tag.toNat) a := by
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
      exact r.escaped h step (live rv) same input rd mode scan pos
    rw [if_neg escape] at step
    exact r.literal h step (live rv) same input rd (mode ▸ scan : w 11 ≠ 0) escape

theorem Reader.scan (r : Reader text start compact take)
    (headers : Headers text bytes addr start) (loop : LoopEntry text start reader)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 2)
    (dir : ReleaseControl.Directory) (current : Option Nat) (depth : Nat) :
    OperandStep text domain s v pc p len m (ReleaseRange.physical dir current depth b bs) := by
  obtain ⟨repeat_, c, d', e, branch⟩ := no_control (b := b) (by rw [family]; decide)
  have ff := no_cf (b := b) (by rw [family]; decide)
  have route : handler b = 78 := by rw [handler, if_neg repeat_, if_neg ff, family]; rfl
  have normal : Pending d b := ⟨fun z => (pool z).elim, fun _ => by rw [route]; decide⟩
  obtain ⟨_, w, keep, frame, hit⟩ := headers.scan entry ram h input bound field pointer scan
    normal (fun _ => ⟨rom.toRodata, rom.protectedTable⟩)
  rw [offset, if_neg (not_or.mpr ⟨pool, repeat_⟩), route] at hit
  have eq : ReleaseRange.physical dir current depth b bs = ReleaseConstantFields.frame bs := by
    cases ok : ReleaseConstantFields.frame bs <;>
      simp [ReleaseRange.physical, ReleaseControl.frame, family, c, d', e, branch, ok] <;> rfl
  rw [eq]
  have pos : len-(b::bs).length+1 = len-bs.length := by
    have rem := input.remaining
    rw [List.length_cons] at rem ⊢
    omega
  exact r.peek loop h hit frame h.consumedOutside (h.afterHeader input)
    (keep 5 (by decide) (by decide) (by decide) (by decide))
    ((keep 6 (by decide) (by decide) (by decide) (by decide)).trans pos)
    (keep 11 (by decide) (by decide) (by decide) (by decide)) scan
    (keep 12 (by decide) (by decide) (by decide) (by decide))
    ((congrArg (·+1) (keep 16 (by decide) (by decide) (by decide) (by decide))).trans pos)
    (keep 17 (by decide) (by decide) (by decide) (by decide))

theorem Reader.preflight (r : Reader text start compact take)
    (headers : Headers text bytes addr start) (loop : LoopEntry text start reader)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m (b::bs)) (scan : v 11 ≠ 0)
    (bound : v 10+360 ≤ 2^64) (field : Mapped domain 8 (v 10+352))
    (pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d) (pool : d ≠ 0)
    (rom : Constants domain v addr bytes m) (family : b.toNat / 16 = 2)
    {fs : List Native.Scan.Saved} (state : ScanState v m ⟨pos, len, fs⟩)
    (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (grammar : Native.Scan.Grammar) (dir : ReleaseControl.Directory) (current : Option Nat)
    (read : grammar.read = ReleaseRange.physical dir current) :
    OperandReply text domain s v pc p m wire (grammar.step wire ⟨pos, len, fs⟩) := by
  refine OperandStep.preflight grammar ?_ state ok wireAt input apart
  rw [read]
  exact r.scan headers loop entry ram h input scan bound field pointer pool rom family dir current _

end Constant

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
