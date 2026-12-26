import Zstd.Huffman.WeightsMemory

/-! Clearing the twelve histogram bins before the last symbol store
    preserves earlier symbols. Conversely the new symbol cannot reach
    the first bin, even with 255 output bytes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {w t u v : Registers} {a m b : RAM} {input : ByteArray}
  {table : Zstd.Table} {s : Cpu} {left first second n fuel : Nat} {e : Zstd.Entry}
  {done : List Nat}

def finalRAM (u : Registers) (m : RAM) (n x : Nat) :=
  storeLE (Histogram.cleared u m) 1 (u 2+212+n) x

theorem finalRAM.bins {x : Nat} (room : n < 255) (i : Nat) (small : i ≤ 11) :
    readLE (finalRAM u m n x) 4 (Histogram.slot u i) = 0 := by
  refine (read_same (other := Histogram.cleared u m) _ _ ?_).trans ?_
  · intro p lo hi
    unfold Histogram.slot at lo
    exact store_outside _ _ _ _ _ (by omega)
  simpa using (Histogram.cleared.read u m).read i small

theorem finalRAM.keep {x : Nat} (written : Written w a m done)
    (stack : u 2 = sp w) (i : Nat) (weights : i < sp w+212 ∨ sp w+212+(done.length+1) ≤ i)
    (bins : i < sp w+472 ∨ sp w+520 ≤ i) :
    finalRAM u m done.length x i = a i := by
  rw [finalRAM,store_outside _ _ _ _ _ (by omega),
    (Histogram.cleared.read u m).outside i (by omega),written.outside i (by omega)]

theorem finalRAM.data {x : Nat} (written : Written w a m done) (stack : u 2 = sp w)
    (room : done.length < 255) (bound : x < 12)
    (i y : Nat) (get : (done ++ [x])[i]? = some y) :
    (finalRAM u m done.length x (sp w+212 + i)).toNat = y := by
  have before : Written w (Histogram.cleared u m) (Histogram.cleared u m) done := by
    refine ⟨?_,fun _ _ => rfl⟩
    intro j value found
    have := (List.getElem?_eq_some_iff.mp found).choose
    rw [(Histogram.cleared.read u m).outside _ (by omega),written.data j _ found]
  rw [finalRAM,stack]
  exact (before.push x (by omega)).data i y get

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
