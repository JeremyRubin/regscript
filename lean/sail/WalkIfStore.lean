import WalkIfMemory

/-! Store the continuation and rejoin the common IF return path. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Conditional

open Native.Scan

variable {domain : Nat → Prop} {v u w t : Registers} {pc p len start byte compact fuel : Nat}
  {m a z : RAM} {s : Cpu} {text : List Nat} {bs rest wire : List UInt8} {fs : List Saved}
  {n pos yes no d addr : Nat} {cond : UInt8} {bytes : List Nat}
  {mid stop : Nat}

theorem Reader.reject (r : Reader text start byte compact)
    (hit : Link.AtPC text domain s fuel (start+144) w a) (live : Frame domain v pc w a)
    (zero : w 10 = 0) : ScanReply text domain s v pc a (.inl .malformed) := by
  have out := r.exit_.packed hit live
  rw [zero] at out
  exact ⟨_,out,fun _ _ _ _ => rfl⟩

theorem Reader.push (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+233) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v)
    (rd : w 10 = v 12) (limit : w 19 = mid) (small : n < 36)
    (depth : readLE a 4 (v 12+460) = n) :
    More text domain s v pc (deepen v n (storeLE a 8 (v 12+8) mid)) := by
  let t := pushedRegs rv w n
  have inc : rv.low (t 11) = n+1 :=
    (show ∀ i : Fin 36, rv.low (rv.plus (rv.signed 32 i.val) 1) = i.val+1
      by decide +kernel) ⟨n,small⟩
  have := stack.room
  have := stack.apart
  have := h.top
  have := live.sp
  have next : Link.AtPC text domain s (fuel+5) (start+346) t
      (deepen v n (storeLE a 8 (v 12+8) mid)) := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.entry.push, rd, limit,
      show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (stack.field (by decide)) depth ?_
    exact Link.Reaches.store rfl (Link.Reaches.store inc (Link.Reaches.tail _ _ _ _))
  have kept : Frame domain v pc t (deepen v n (storeLE a 8 (v 12+8) mid)) := by
    unfold t pushedRegs
    iterate 2 refine Frame.write ?_ _ _ (by decide)
    apply live.keep (Restores.refl _)
    intro i lo hi
    unfold deepen
    iterate 2 rw [store_outside _ _ _ _ _ (by omega)]
  exact r.exit_.packed (next.then_tail r.exit_.image (by decide) (r.entry.done rv t))
    (kept.write 10 _ (by decide))

theorem Reader.accept (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+230) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v)
    (apart : v 12+472 ≤ v 2-4000 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (slot : w 14 = v 12+12*fs.length) (rd : w 10 = v 12) (limit : w 11 = len)
    (resume : w 12 = pos+yes+no) (splitPC : w 19 = pos+yes)
    (within : pos+yes+no ≤ len) (cursor : readLE a 8 (v 12+16) = pos) :
    Advances text domain s v pc a (pushed pos len yes no fs) := by
  let z := recordSlot v fs.length len (pos+yes+no) a
  have := stack.room
  have done : Link.AtPC text domain s (fuel+3) (start+233) w z := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.entry.save, slot, limit, resume,
      show rv.plus (v 12+12*fs.length) 24 = v 12+12*fs.length+24 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12+12*fs.length) 28 = v 12+12*fs.length+28 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12+12*fs.length) 32 = v 12+12*fs.length+32 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.store (show rv.low len = len from Nat.mod_eq_of_lt fits) ?_
    refine Link.Reaches.store (show rv.low (pos+yes+no) = pos+yes+no from Nat.mod_eq_of_lt (by omega)) ?_
    exact Link.Reaches.store (show rv.low 0 = 0 by rfl) (Link.Reaches.tail _ _ _ _)
  have same (i : Nat) (away : i < v 12+12*fs.length+24 ∨ v 12+12*fs.length+36 ≤ i) :
      z i = a i := by
    unfold z recordSlot
    iterate 3 rw [store_outside _ _ _ _ _ (by omega)]
  have frame := live.keep (a := z) (Restores.refl _) (fun i lo hi =>
    same i (by have := live.top; omega))
  have depth : readLE z 4 (v 12+460) = fs.length :=
    (read_same _ _ fun i lo hi => same i (by omega)).trans fields.depth
  refine ⟨_, r.push h done frame stack rd splitPC small depth,
    savedState small fits within fields cursor, ?_⟩
  intro i _ range count
  change deepen v fs.length (save v fs.length len (pos+yes) (pos+yes+no) a) i = a i
  rw [deepen, store_outside _ _ _ _ _ (by omega)]
  exact save.outside i (by omega) (by omega)

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
