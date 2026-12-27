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
  have rd : rv.plus (t 8) 0 = v 12 := by
    rw [data.reader]
    exact Nat.mod_eq_of_lt (by omega)
  have splitPC : rv.plus (t 2) 16 = base v+16 := by
    rw [data.sp]
    exact Nat.mod_eq_of_lt (by omega)
  cases yes with
  | true =>
    change Link.AtPC _ _ _ k (start+516) _ _ at done
    have next : Link.AtPC text domain s (k+3) (start+212)
        (put (put t 10 (v 12)) 11 mid) z := by
      apply done.then_segment image (by decide)
      rw [code.left, rd, splitPC]
      exact Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega))
        data.splitPC (Link.Reaches.tail _ _ _ _)
    exact r.push h next ((frame.write 10 _ (by decide)).write 11 _ (by decide))
      stack rfl rfl small count
  | false =>
    change Link.AtPC _ _ _ k (start+525) _ _ at done
    let out := fun (op : Alu) =>
      let x := op.plus 0 (2^64-1)
      let u := put (put t 10 x) 12 (op.right x 32)
      let u := put (put (put u 10 (v 12)) 11 mid) 11 stop
      put u 11 (op.mask stop (u 12))
    have facts (op : Alu) : out op 10 = v 12 ∧
        out op 11 = op.mask stop (op.right (op.plus 0 (2^64-1)) 32) ∧ Preserved t (out op) := by
      refine ⟨rfl, rfl, ?_⟩
      unfold out
      iterate 6 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .refl _
    obtain ⟨reader, size, same⟩ := facts rv
    have bound : stop < 2^32 := by omega
    have masked : out rv 11 = stop :=
      size.trans (Nat.and_two_pow_sub_one_of_lt_two_pow bound)
    have resume : rv.plus (t 2) 24 = base v+24 := by
      rw [data.sp]
      exact Nat.mod_eq_of_lt (by omega)
    have addr : rv.plus (t 8) 16 = v 12+16 := by
      rw [data.reader]
      exact Nat.mod_eq_of_lt (by omega)
    have next : Link.AtPC text domain s (k+8) (start+212) (out rv)
        (storeLE z 8 (v 12+16) mid) := by
      apply done.then_segment image (by decide)
      rw [code.right, splitPC, addr, rd, resume]
      refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) data.splitPC ?_
      refine Link.Reaches.store rfl ?_
      refine Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega))
        ((read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans data.resume) ?_
      exact Link.Reaches.tail _ _ _ _
    rw [branchRAM.right]
    refine r.push h next ?_ stack reader masked small ?_
    · apply frame.keep (fun i _ q => same i q)
      have := frame.sp
      exact fun i lo hi => store_outside _ _ _ _ _ (by omega)
    exact (read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))).trans count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
