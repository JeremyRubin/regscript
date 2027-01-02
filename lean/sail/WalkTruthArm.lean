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
    (fields : Target v w a n mid stop) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (within : stop ≤ len)
    (limit : readLE a 8 (v 12+8) = len) (depth : readLE a 4 (v 12+460) = n) :
    More text domain s v pc (deepen v n (branchRAM v n len mid stop yes a)) := by
  have image := r.exit_.image
  obtain ⟨k, t, kept, done⟩ := code.store image result fields h stack small fits within limit
  let z := recordSlot v n len stop a
  have := h.top
  have := h.room
  have := h.fits 2
  have := stack.room
  have := stack.apart
  have other (i : Nat) (away : i < v 12+24 ∨ v 12+456 ≤ i) : z i = a i := by
    unfold z recordSlot
    iterate 3 rw [store_outside _ _ _ _ _ (by omega)]
  have data : Target v t z n mid stop :=
    (fields.keep kept).stored (fun i lo hi => other i (by omega))
  have frame : Frame domain v pc t z := by
    apply live.keep (fun i _ q => kept i q)
    have := live.sp
    exact fun i lo hi => other i (by omega)
  have count : readLE z 4 (v 12+460) = n :=
    (read_same _ _ (fun i lo hi => other i (by omega))).trans depth
  have rd : rv.plus (t 9) 0 = v 12 := by
    rw [data.reader]
    exact Nat.mod_eq_of_lt (by omega)
  cases yes with
  | true =>
    change Link.AtPC _ _ _ k (start+530) _ _ at done
    have next : Link.AtPC text domain s (k+2) (start+233) (put t 10 (v 12)) z := by
      apply done.then_segment image (by decide)
      rw [code.left, rd]
      exact Link.Reaches.tail _ _ _ _
    exact r.push h next (frame.write 10 _ (by decide)) stack rfl data.splitPC small count
  | false =>
    change Link.AtPC _ _ _ k (start+548) _ _ at done
    let out := fun (op : Alu) =>
      let x := op.plus 0 (2^64-1)
      let u := put (put t 10 x) 12 (op.right x 32)
      let u := put (put u 10 (v 12)) 11 stop
      put u 19 (op.mask stop (u 12))
    have reader : out rv 10 = v 12 := rfl
    have bound : stop < 2^32 := by omega
    have masked : out rv 19 = stop := Nat.and_two_pow_sub_one_of_lt_two_pow bound
    have resume : rv.plus (t 2) 8 = base v+8 := by
      rw [data.sp]
      exact Nat.mod_eq_of_lt (by omega)
    have addr : rv.plus (t 9) 16 = v 12+16 := by
      rw [data.reader]
      exact Nat.mod_eq_of_lt (by omega)
    have next : Link.AtPC text domain s (k+7) (start+233) (out rv)
        (storeLE z 8 (v 12+16) mid) := by
      apply done.then_segment image (by decide)
      rw [code.right, data.splitPC, addr, rd, resume]
      refine Link.Reaches.store rfl ?_
      refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega))
        ((read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans data.resume) ?_
      exact Link.Reaches.tail _ _ _ _
    rw [branchRAM.right]
    refine r.push h next ?_ stack reader masked small ?_
    · unfold out
      iterate 5 refine Frame.write ?_ _ _ (by decide)
      apply frame.keep (.refl _)
      have := frame.sp
      exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
    exact (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
