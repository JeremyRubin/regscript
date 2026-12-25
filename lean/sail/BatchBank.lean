import BatchCursor

/-! Combine the two word reads and rs_cursor in scan mode. The
selected bank is written to scratch. The age arena is never needed. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseBatch

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w : Registers} {pc d c count fuel source n p len : Nat} {m a : RAM} {bs : Bytes}

theorem Cursor.run (code : Cursor (loadLinked text 0) l c) (image : Link.Image text)
    (ids : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (hit : Link.AtPC text domain s fuel (l.start+54) w m)
    (state : Active domain v pc d w m) (stack : Mapped domain 176 (base v))
    (fields : Bindings domain v d count m) (scan : v 13 = 1)
    (selector : w 11 = rv.signed 32 source) (nz : source ≠ 0)
    (arg : readLE m 4 (base v+64) = n) :
    if source ≤ 2*count then
      let a := bankWrite v d source m
      ∃ u, Active domain v pc d u a ∧ u 22 = w 22 ∧ u 26 = w 26 ∧
        Link.AtPC text domain s (fuel+20) (l.start+39) u a
    else
      ∃ u, Preserved v u ∧ u 10 = 0 ∧ Link.AtPC text domain s (fuel+30) pc u m := by
  let t := put (bankArgs rv w d n) 1 (address (l.start+60))
  let r := put (put t 15 (rv.signed 32 count)) 15 (rv.leftWord (rv.signed 32 count) 1)
  obtain ⟨called, dst, age, enter⟩ := code.call image hit state stack fields arg
  obtain ⟨tested, next⟩ := code.check image enter called fields rfl selector nz
  have link : r 1 = address (l.start+60) := rfl
  have target := target_aligned code.room (by unfold address origin; omega)
  split
  · rename_i valid
    rw [if_pos valid] at next
    have skip : r 14 = 0 := by
      change t 14 = 0
      rw [show t 14 = _ from age, (state.scanning scan).2.2]
      rfl
    obtain ⟨u, live, ra, index, ptr, done⟩ :=
      code.write image next tested fields rfl selector nz valid dst skip
    have ret := code.success u
    rw [ra.trans link, target, dispatch_zero] at ret
    let z := put u 10 1
    have active : Active domain v pc d z (bankWrite v d source m) :=
      live.move ((Fixed.refl u).put 10 _ (by decide))
    have status := code.status z
    rw [if_neg (by change (1 : Nat) ≠ 0; decide : z 10 ≠ 0)] at status
    have mode := code.mode z
    rw [active.scan, scan, if_pos (by decide : (1 : Nat) ≠ 0)] at mode
    have ok := (done.then_tail image (by decide) ret).then_tail image (by decide) status
    exact ⟨z, active, index, ptr, ok.then_tail image (by decide) mode⟩
  · rename_i invalid
    rw [if_neg invalid] at next
    have ret := code.failure r
    rw [link, target, dispatch_zero] at ret
    have status := code.status (put r 10 0)
    rw [if_pos (show put r 10 0 10 = 0 from rfl)] at status
    have bad := (next.then_tail image (by decide) ret).then_tail image (by decide) status
    exact (tested.move ((Fixed.refl r).put 10 _ (by decide))).reject image ids pop bad

theorem bankWrite_value (v : Registers) (d source : Nat) (m : RAM) :
    readLE (bankWrite v d source m) 4 (base v+44) = readLE m 1 (d + (source-1)/2 + 1592) :=
  read_store _ _ _ _ (Nat.lt_trans (read_fits _ _ _) (by decide : 256^1 < 256^4))

theorem bankWrite_outside (v : Registers) (d source : Nat) (m : RAM) (i : Nat)
    (away : i < base v+44 ∨ base v+48 ≤ i) : bankWrite v d source m i = m i :=
  store_outside _ _ _ _ _ away

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
