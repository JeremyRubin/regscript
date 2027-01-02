import WalkResume

/-! When an IF range ends, scan enters the adjacent false arm
if one remains. Execution and the last arm both pop the frame. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Ranges (text : List Nat) (start : Nat) : Prop where
  image : Link.Image text
  push : Entry (loadLinked text 0) start
  endCode : EndCode (loadLinked text 0) start
  locate : Locate (loadLinked text 0) start
  resume : Resume (loadLinked text 0) start
  pop : Link.Epilogue (loadLinked text 0) (start+170) 112 slots

variable {domain : Nat → Prop} {v w : Registers} {pc p len start n pos parent fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat}

def More (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) : Prop :=
  ∃ cost t, Preserved v t ∧ t 10 = 3 ∧ Link.AtPC text domain s cost pc t m

def afterIf (v : Registers) (len n parent pos : Nat) (m : RAM) :=
  if v 11 ≠ 0 ∧ len < pos then storeLE (saved v m) 8 (v 12+8) pos
  else restoreRange v n parent pos (saved v m)

private theorem Ranges.adjacent (code : Ranges text start)
    (h : Caller domain v pc p len) (stack : Stack domain v)
    (hit : Link.AtPC text domain s fuel (start+105) w (saved v m))
    (keep : Restores (opened v len len) w) (ptr : w 12 = v 12) (endPos : w 10 = pos) :
    More text domain s v pc (storeLE (saved v m) 8 (v 12+8) pos) := by
  have next : Link.AtPC text domain s (fuel+2) (start+169) w
      (storeLE (saved v m) 8 (v 12+8) pos) := by
    apply hit.then_segment code.image (by decide)
    rw [code.resume.adjacent, ptr, endPos,
      show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by have := stack.room; omega)]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have same : SameSpills v (saved v m) m := fun _ _ _ => rfl
  exact ⟨_, code.resume.finish code.image code.pop h next keep (same.write stack h (by decide))⟩

private theorem Ranges.choose (code : Ranges text start)
    (h : Caller domain v pc p len) (stack : Stack domain v) (small : n < 36)
    (fields : Range v n parent pos (saved v m))
    (hit : Link.AtPC text domain s fuel (start+102) w (saved v m))
    (keep : Restores (opened v len len) w) (mode : w 11 = v 11) (ptr : w 12 = v 12)
    (limit : w 17 = len) (addr : w 13 = v 12+12*n) (index : w 14 = n) :
    More text domain s v pc (afterIf v len n parent pos m) := by
  have same : SameSpills v (saved v m) m := fun _ _ _ => rfl
  have test := code.resume.mode w
  rw [mode] at test
  unfold afterIf
  by_cases execute : v 11 = 0
  · rw [if_pos execute] at test
    rw [if_neg (fun h => h.1 execute)]
    have enter := hit.then_tail code.image (by decide) test
    exact ⟨_, code.resume.restore code.image code.pop h enter keep same stack small
      fields ptr addr index⟩
  rw [if_neg execute] at test
  have enter := hit.then_tail code.image (by decide) test
  have result : Link.AtPC text domain s (fuel+3)
      (if len ≥ pos then start+164 else start+105) (put w 10 pos) (saved v m) := by
    apply enter.then_segment code.image (k := 2) (by decide)
    rw [code.resume.split, limit, addr,
      show rv.plus (v 12+12*n) 28 = v 12+12*n+28 from
        Nat.mod_eq_of_lt (by have := stack.room; omega)]
    refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega)) fields.resume ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  have kept : Restores (opened v len len) (put w 10 pos) := by
    intro i other quiet
    rw [put, if_neg (show i ≠ 10 by rintro rfl; contradiction)]
    exact keep i other quiet
  by_cases last : len ≥ pos
  · rw [if_pos last] at result
    rw [if_neg (fun h => Nat.not_lt_of_ge last h.2)]
    exact ⟨_, code.resume.restore code.image code.pop h result kept same stack small
      fields ptr addr index⟩
  rw [if_neg last] at result
  rw [if_pos (And.intro execute (Nat.lt_of_not_ge last))]
  exact code.adjacent h stack result kept ptr rfl

theorem Ranges.branch (code : Ranges text start) (entry : Ready s v (ptr start))
    (ram : Covers s m domain) (h : Caller domain v pc p len)
    (input : OperandReader (v 12) p len m []) (stack : Stack domain v)
    (small : n < 36) (depth : readLE m 4 (v 12+460) = n+1)
    (branch : readLE m 2 (v 12+12*n+34) = 0)
    (fields : Range v n parent pos m) :
    More text domain s v pc (afterIf v len n parent pos m) := by
  have hit := code.locate.enter code.image code.push code.endCode entry ram h input stack
    small depth branch
  rw [if_pos rfl] at hit
  have values := stacked_values v len 0 small stack.room
  exact code.choose h stack small (fields.saved stack h small) hit (stacked_kept v len n 0)
    rfl rfl rfl values.1 values.2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
