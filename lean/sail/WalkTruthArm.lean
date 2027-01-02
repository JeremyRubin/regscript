import WalkTruthDecision

/-! The true arm keeps the cursor and shortens the limit. The
  false arm sets the cursor to the split and runs up to resume.
  Both paths return success through the shared depth increment. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}
variable {yes : Bool}

theorem branchRAM.keep {i : Nat} (small : n < 36)
    (away : i < v 12+8 ∨ v 12+456 ≤ i) :
    branchRAM v n len mid stop yes a i = a i := by
  unfold branchRAM
  split
  · exact save.outside i (by omega) (by omega)
  rw [save.outside i (by omega) (by omega), store_outside _ _ _ _ _ (by omega)]

theorem TruthCode.arm (code : TruthCode (loadLinked text 0) start source)
    (r : Reader text start byte compact)
    (result : Decision text domain s w a start (some yes))
    (live : Frame domain v pc w a) (h : Caller domain v pc p len)
    (fields : Target v w n mid stop) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) (depth : readLE a 4 (v 12+460) = n) :
    More text domain s v pc (deepen v n (branchRAM v n len mid stop yes a)) := by
  have image := r.exit_.image
  obtain ⟨k, t, kept, done⟩ := code.store image result fields stack small fits within limit
  let z := recordSlot v n len stop a
  have := h.top
  have := h.room
  have := h.fits 2
  have := stack.room
  have := stack.apart
  have other (i : Nat) (away : i < v 12+24 ∨ v 12+456 ≤ i) : z i = a i := by
    unfold z recordSlot
    iterate 3 rw [store_outside _ _ _ _ _ (by omega)]
  have data := fields.keep kept
  have frame : Frame domain v pc t z := by
    apply live.keep (fun i _ q => kept i q)
    have := live.sp
    exact fun i lo hi => other i (by omega)
  have count : readLE z 4 (v 12+460) = n :=
    (read_same _ _ (fun i lo hi => other i (by omega))).trans depth
  cases yes with
  | true =>
    change Link.AtPC _ _ _ k (start+664) _ _ at done
    have next := done.then_tail image (by decide) (code.left t)
    exact r.push h next frame stack data.reader data.splitPC small count
  | false =>
    change Link.AtPC _ _ _ k (start+693) _ _ at done
    let out := fun (op : Alu) =>
      let x := op.right (op.plus 0 (2^64-1)) 32
      put (put (put t 10 (op.plus 0 (2^64-1))) 10 x) 19 (op.mask stop x)
    have reader : out rv 9 = v 12 := data.reader
    have bound : stop < 2^32 := by omega
    have masked : out rv 19 = stop := Nat.and_two_pow_sub_one_of_lt_two_pow bound
    have addr : rv.plus (t 9) 16 = v 12+16 := by
      rw [data.reader]
      exact Nat.mod_eq_of_lt (by omega)
    have next : Link.AtPC text domain s (k+5) (start+317) (out rv)
        (storeLE z 8 (v 12+16) mid) := by
      apply done.then_segment image (by decide)
      rw [code.right, data.splitPC, addr, data.resume]
      exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
    rw [branchRAM.right]
    refine r.push h next ?_ stack reader masked small ?_
    · unfold out
      iterate 3 refine Frame.write ?_ _ _ (by decide)
      apply frame.keep (.refl _)
      have := frame.sp
      exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
    exact (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
