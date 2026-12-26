import ZstdFseWireFault
import ZstdFseWireDistribution

/-! A failed two-bit skip may be reported at different times. The
    machine tests the alphabet after each skip. The wire parser can
    instead run out of bits before testing the sum of the whole run. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Zstd (distribution bitRead zeroRun)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {w t r u : Registers} {m a : RAM}
  {counts : Array Int} {input : ByteArray} {base pos : Nat}

private theorem StoreFault.wire (fault : StoreFault u a)
    (state : LoopState domain w m u a (u 13)) (bounds : StoreBounds u)
    (live : 0 < t 19) (f : Frequency t a r u)
    (cursor : BitCursor input base pos t a) (apart : sp w+120 ≤ base ∨ base + input.size ≤ sp w)
    (acc : Accounts w t a counts) (fuel : Nat) :
    distribution bitRead input (w 14) pos (t 19) counts (fuel+1) = none := by
  obtain ⟨zero,y,out,skip⟩ := fault
  obtain ⟨bound,_,_,val,cur⟩ := f.wire cursor
  have idx : u 13 = t 13 := by apply f.kept <;> decide
  have room : counts.size < w 14 := by
    rw [acc.size,← idx,← state.alphabet]
    exact bounds.room
  have after := cur.stored out bounds (by rw [state.frequencies]; omega)
  have alpha : y 15 = w 14 := Eq.trans (by apply out.kept <;> decide) state.alphabet
  have ptr : y 21 = u 21 := by apply out.kept <;> decide
  have bad := skip.wire after alpha (by rw [ptr]; exact state.pos) (w 14)
  rw [wireStep live room fuel (u 23) bound val,if_pos zero]
  generalize eq : zeroRun bitRead input _ (w 14) = result
  cases result with
  | none => rfl
  | some pair =>
    obtain ⟨k,last⟩ := pair
    have := bad k last eq
    have full : ¬(counts.push (Int.ofNat (u 23)-1)).size+k < w 14 := by
      rw [out.count,idx] at this
      rw [Array.size_push,acc.size]
      omega
    simp only [bind,Option.bind_some,guard,if_neg full]
    <;> rfl

theorem Aborted.wire (abort : Aborted domain w m t a) (acc : Accounts w t a counts)
    (cursor : BitCursor input base pos t a) (apart : sp w+120 ≤ base ∨ base + input.size ≤ sp w)
    (fuel : Nat) : distribution bitRead input (w 14) pos (t 19) counts fuel = none := by
  induction abort generalizing counts pos fuel with
  | read h live fault => exact fault.wire h live cursor acc.size fuel
  | skip live f state bounds fault =>
    cases fuel with
    | zero => rfl
    | succ k => exact fault.wire state bounds live f cursor apart acc k
  | step head _ ih =>
    cases fuel with
    | zero => rfl
    | succ k =>
      obtain ⟨last,final,eq⟩ := head.wire acc cursor apart k
      rw [eq]
      exact ih (acc.step head) final k

theorem LateFailure.wire (bad : LateFailure domain w m) (h : ReaderInput domain w m)
    (nonempty : size w m ≠ 0) (len : size w m = input.size)
    (away : w 12+4 ≤ src w m ∨ src w m+size w m ≤ w 12)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = Zstd.byteAt input i) :
    log w m = bitRead input 0 4 + 5 ∧
      let decoded := distribution bitRead input (w 14) 4 (2^log w m) #[] (w 14+1)
      decoded = none ∨ ∃ counts stop, decoded = some (counts,stop) ∧
        (counts.filter (· != 0)).length < 2 := by
  obtain ⟨t,init,reason⟩ := bad
  obtain ⟨cursor,first⟩ := BitCursor.initial h.frame init len nonempty h.fits h.separate away bytes
  have apart : sp w+120 ≤ src w m ∨ src w m + input.size ≤ sp w := by
    have := h.frame.top
    have := h.separate
    omega
  refine ⟨first,?_⟩
  rw [← init.remaining]
  rcases reason with fault | ⟨z,b,fields,cap,few,trace⟩
  · exact .inl (fault.wire (Accounts.initial init) cursor apart _)
  obtain ⟨counts,acc,eq⟩ := trace.wire (Accounts.initial init) cursor apart cap
    (fuel := w 14+1) (by omega)
  exact .inr ⟨_,_,eq,by rw [acc.nonzero]; exact few⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
