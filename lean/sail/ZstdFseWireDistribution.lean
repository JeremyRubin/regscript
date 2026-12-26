import ZstdFseAccounts
import ZstdFseWire
import ZstdFseWireState
import ZstdFseWireSkip
import ZstdFseReader

/-! Compare completed machine distributions directly with the wire
    parser on the original byte array. Include the final unused bits
    when rounding up to the first byte of the following stream. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Zstd (distribution forward bitRead zeroRun)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {w t r u v z : Registers} {m a b : RAM} {fields : Fields}
  {counts : Array Int} {input : ByteArray} {base pos n fuel : Nat}

private theorem forwardEq (bound : pos + n ≤ 8 * input.size) :
    forward bitRead input pos n = some (bitRead input pos n) := by
  rw [Nat.mul_comm] at bound
  simp [forward,guard,bound]

private theorem wireStep (live : 0 < t 19) (room : counts.size < w 14)
    (fuel : Nat) (value : Nat) :
    let width := (t 19+1).log2
    let low := bitRead input pos width
    let more := decide (ZstdFse.threshold (t 19) ≤ low)
    let stop := pos + width + more.toNat
    let extra := if more then bitRead input (pos+width) 1 else 0
    let stored := counts.push (Int.ofNat value - 1)
    stop ≤ 8 * input.size → value = ZstdFse.readCount (t 19) low (extra != 0) →
    distribution bitRead input (w 14) pos (t 19) counts (fuel+1) =
      if value = 1 then do
        let (k,last) ← zeroRun bitRead input stop (w 14)
        guard (stored.size+k < w 14)
        distribution bitRead input (w 14) last (t 19) (stored ++ Array.replicate k 0) fuel
      else distribution bitRead input (w 14) stop
        (t 19 - (value-1+ZstdFse.tailSlot value)) stored fuel := by
  intro width low more stop extra stored fits val
  have enough : pos + width ≤ 8 * input.size := by unfold stop at fits; omega
  dsimp only [width] at enough
  rw [distribution,if_neg (by omega)]
  simp only [guard,room,if_true,bind,pure,Option.bind_some,forwardEq enough]
  by_cases yes : more = true
  · have full : pos + (t 19+1).log2 + 1 ≤ 8 * input.size := by
      rw [show stop = pos + width + more.toNat from rfl,yes] at fits
      exact fits
    dsimp only [more,low,width] at yes
    dsimp only [extra,more,low,width] at val
    rw [if_pos yes] at val
    simp only [if_pos yes,forwardEq full,Option.bind_some,← val]
    <;> rfl
  dsimp only [more,low,width] at yes
  dsimp only [extra,more,low,width] at val
  rw [if_neg yes] at val
  simp only [if_neg yes,← val]
  <;> rfl

private theorem Iteration.wire (step : Iteration domain w m t a r u v)
    (acc : Accounts w t a counts) (cursor : BitCursor input base pos t a)
    (apart : sp w+120 ≤ base ∨ base + input.size ≤ sp w) (fuel : Nat) :
    ∃ last, BitCursor input base last v (storedFrequency u a) ∧
      distribution bitRead input (w 14) pos (t 19) counts (fuel+1) =
        distribution bitRead input (w 14) last (v 19)
          (counts.push (Int.ofNat (u 23)-1) ++ Array.replicate (v 13 - (t 13+1)) 0) fuel := by
  obtain ⟨bound,_,_,val,cur⟩ := step.read.wire cursor
  have room : counts.size < w 14 := by
    rw [acc.size,← step.index,← step.before.alphabet]
    exact step.bounds.room
  rw [wireStep step.live room fuel (u 23) bound val]
  obtain ⟨y,out,skip⟩ := step.store
  have after := cur.stored out step.bounds (by rw [step.before.frequencies]; omega)
  have mass := step.mass
  split
  · next zero =>
    rw [if_pos zero] at skip
    have alpha : y 15 = w 14 := Eq.trans (by apply out.kept <;> decide) step.before.alphabet
    obtain ⟨last,read,final,lt,ge⟩ := skip.wire after alpha
    have eq : y 22 = t 13+1 := by rw [out.count,step.index]
    rw [eq] at ge read
    rw [zero] at mass
    have rem : t 19 = v 19 := by simp [ZstdFse.tailSlot] at mass; omega
    have test : (counts.push (Int.ofNat (u 23)-1)).size + (v 13 - (t 13+1)) < w 14 := by
      rw [Array.size_push,acc.size]; omega
    refine ⟨last,final,?_⟩
    rw [read]
    simp only [bind,Option.bind_some,guard,test,if_true,pure,rem]
  next present =>
    rw [if_neg present] at skip
    have rem : t 19 - (u 23 - 1 + ZstdFse.tailSlot (u 23)) = v 19 := by omega
    refine ⟨_,by rwa [skip],?_⟩
    rw [rem,step.next present,Nat.sub_self]
    simp

theorem Parsed.wire (trace : Parsed domain w m z b t a fields)
    (acc : Accounts w t a counts) (cursor : BitCursor input base pos t a)
    (apart : sp w+120 ≤ base ∨ base + input.size ≤ sp w) (bound : z 13 ≤ w 14)
    (room : w 14 < t 13 + fuel) :
    ∃ result, Accounts w z b result ∧
      distribution bitRead input (w 14) pos (t 19) counts fuel =
        some (result.toList,input.size - z 9) := by
  induction trace generalizing counts pos fuel with
  | done empty =>
    cases fuel with
    | zero => omega
    | succ k =>
      have bits := cursor.position
      have cache := cursor.cached
      refine ⟨counts,acc,?_⟩
      rw [distribution,if_pos empty,show (pos+7)/8 = input.size - z 9 by omega]
      rfl
  | @step t a r u v fields head _ ih =>
    have within := head.before.alphabet
    have lt := head.bounds.room
    have idx := head.index
    have progress := head.progress
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨last,final,eq⟩ := head.wire acc cursor apart k
      rw [eq]
      exact ih (acc.step head) final (by omega)

theorem BuilderInput.wire (call : BuilderInput domain w m t z b)
    (h : ReaderInput domain w m) (len : size w m = input.size)
    (away : w 12+4 ≤ src w m ∨ src w m+size w m ≤ w 12)
    (bytes : ∀ i, i < input.size → (m (src w m + i)).toNat = Zstd.byteAt input i) :
    log w m = bitRead input 0 4 + 5 ∧
      ∃ counts, Accounts w z b counts ∧
        distribution bitRead input (w 14) 4 (2^log w m) #[] (w 14+1) =
          some (counts.toList,input.size - z 9) := by
  have := call.state.consumed
  have := call.state.endPtr
  obtain ⟨cursor,first⟩ := BitCursor.initial h.frame call.initial len (by omega) h.fits
    h.separate away bytes
  obtain ⟨_,trace⟩ := call.trace
  have apart : sp w+120 ≤ src w m ∨ src w m + input.size ≤ sp w := by
    have := h.frame.top
    have := h.separate
    omega
  refine ⟨first,?_⟩
  rw [← call.initial.remaining]
  exact trace.wire (Accounts.initial call.initial) cursor apart
    (by rw [← call.state.alphabet]; exact call.state.count) (by omega)

theorem BuilderInput.committed (call : BuilderInput domain w m t z b)
    (acc : Accounts w z b counts) : Accounts w z (committedInput z b) counts := by
  have := call.state.cursor
  have := call.state.input.above
  have := call.state.input.top
  have := call.state.count
  have := call.state.limit
  refine ⟨acc.size,acc.nonzero,?_⟩
  intro i lt
  have eq : readLE (committedInput z b) 2 (sp w+14+2 * i) = readLE b 2 (sp w+14+2 * i) :=
    read_same _ _ fun j _ hi => committedInput.keep (.inl (by omega))
  rw [eq]
  exact acc.values i lt

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
