import WalkIfMemory

/-! Follow the four stores in enter_branch and the final depth store
  in walk_step. Both sets of saved registers survive the writes. -/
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
    (hit : Link.AtPC text domain s fuel (start+545) w a) (live : Frame domain v pc w a)
    (zero : w 10 = 0) : ScanReply text domain s v pc a (.inl .malformed) := by
  have out := r.exit_.packed hit live
  rw [zero] at out
  exact ⟨_,out,fun _ _ _ _ => rfl⟩

theorem Reader.push (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+265) w a)
    (live : Frame domain v pc w a) (stack : Stack domain v)
    (rd : w 8 = v 12) (small : n < 36) (depth : readLE a 4 (v 12+460) = n) :
    More text domain s v pc (deepen v n a) := by
  let t := put (put w 10 (rv.signed 32 n)) 10 (rv.plus (rv.signed 32 n) 1)
  have inc : rv.low (t 10) = n+1 :=
    (show ∀ i : Fin 36, rv.low (rv.plus (rv.signed 32 i.val) 1) = i.val+1
      by decide +kernel) ⟨n,small⟩
  have := stack.room
  have := stack.apart
  have := h.top
  have := live.sp
  have next : Link.AtPC text domain s (fuel+5) (start+545) (put t 10 (rv.plus 0 1))
      (deepen v n a) := by
    apply hit.then_segment r.exit_.image (by decide)
    rw [r.entry.push, rd,
      show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (stack.field (by decide)) depth ?_
    exact Link.Reaches.store inc (Link.Reaches.tail _ _ _ _)
  have kept : Frame domain v pc (put t 10 (rv.plus 0 1)) (deepen v n a) := by
    unfold t
    iterate 3 refine Frame.write ?_ _ _ (by decide)
    exact live.keep (Restores.refl _) fun i lo hi => store_outside _ _ _ _ _ (by omega)
  exact r.exit_.packed next kept

theorem Reader.stores (r : Reader text start byte compact)
    (hit : Link.AtPC text domain s fuel (start+606) w a) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (slot : w 12 = v 12+12*n+24) (rd : w 11 = v 12)
    (limit : w 17 = len) (resume : w 9 = stop) (splitPC : w 8 = mid) :
    Link.AtPC text domain s (fuel+5) (start+611) (put w 10 (rv.plus 0 1))
      (save v n len mid stop a) := by
  have := stack.room
  apply hit.then_segment r.exit_.image (by decide)
  rw [r.enter.save, slot, rd, limit, resume, splitPC,
    show rv.plus (v 12+12*n+24) 0 = v 12+12*n+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n+24) 4 = v 12+12*n+28 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n+24) 8 = v 12+12*n+32 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show rv.low len = len from Nat.mod_eq_of_lt fits) ?_
  refine Link.Reaches.store (show rv.low stop = stop from Nat.mod_eq_of_lt (by omega)) ?_
  refine Link.Reaches.store (show rv.low 0 = 0 by rfl) ?_
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

theorem Reader.accept (r : Reader text start byte compact)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (start+606) w a)
    (live : Nested layout domain v pc u m w a) (back : u 1 = address (start+264))
    (stack : Stack domain v) (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (small : fs.length < 36) (fits : len < 2^32) (fields : ScanStack v a fs)
    (saved : u 8 = v 12) (slot : w 12 = v 12+12*fs.length+24) (rd : w 11 = v 12)
    (limit : w 17 = len) (resume : w 9 = pos+yes+no) (splitPC : w 8 = pos+yes)
    (within : pos+yes+no ≤ len) (cursor : readLE a 8 (v 12+16) = pos) :
    Advances text domain s v pc a (pushed pos len yes no fs) := by
  have done := r.stores hit stack small fits within slot rd limit resume splitPC
  have written := save.nested (len := len) (mid := pos+yes) (stop := pos+yes+no)
    live h apart small
  obtain ⟨_, t, abi, frame, out, ret⟩ :=
    (written.write 10 (rv.plus 0 1) (by decide)).finish h r.exit_.image r.enter.pop done back
  have test := r.entry.test t
  change t 10 = 1 at out
  rw [if_neg (by omega)] at test
  have next := ret.then_tail r.exit_.image (by decide) test
  refine ⟨_, r.push h next frame stack ((abi 8 rfl).trans saved) small (save.depth small fields),
    savedState small fits within fields cursor, ?_⟩
  intro i _ range count
  rw [deepen, store_outside _ _ _ _ _ (by omega)]
  exact save.outside i (by omega) (by omega)

end Conditional

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
