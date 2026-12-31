import Zstd.Huffman.WeightsFinish
import Zstd.Huffman.WeightsTurn

/-! The loop's fuel is 254 minus the number of symbols already
    written. Exhaustion rejects even a zero-width transition. A
    successful last iteration writes two symbols, for at most 255. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {w t u v : Registers} {a m b : RAM} {input : ByteArray}
  {table : Zstd.Table} {s : Cpu} {left first second n fuel : Nat} {e : Zstd.Entry}
  {done : List Nat}

private theorem lastPair {d : Zstd.Entry} (current : table.entries[first]? = some e)
    (other : table.entries[second]? = some d) (short : left < e.bits)
    (input : ByteArray) (n : Nat) :
    Zstd.weightsLoop Zstd.bitRead input table left first second (n+1) =
      some [e.symbol,d.symbol] := by
  rw [Zstd.weightsLoop,current]
  simp [short,other]

private theorem step (current : table.entries[first]? = some e)
    (enough : e.bits ≤ left) (input : ByteArray) (second n : Nat) (done : List Nat) :
    (Zstd.weightsLoop Zstd.bitRead input table left first second (n+1)).map (done ++ ·) =
      (Zstd.weightsLoop Zstd.bitRead input table (left-e.bits) second
        (e.base+Zstd.bitRead input (left-e.bits) e.bits) n).map ((done ++ [e.symbol]) ++ ·) := by
  rw [Zstd.weightsLoop,current]
  simp [Nat.not_lt.mpr enough,Zstd.field,guard,enough]
  cases Zstd.weightsLoop Zstd.bitRead input table (left-e.bits) second
      (e.base+Zstd.bitRead input (left-e.bits) e.bits) n <;> simp

theorem loop (h : Layout domain w t a input table) (budget : Nat)
    (remaining : done.length+budget = 254) (leftOk : left ≤ 8 * input.size)
    (index : first < 2^table.log) (other : second < 2^table.log)
    (written : Written w a m done) (state : State w t u input left first second done.length)
    (hit : Link.AtPC Verifier.text domain s fuel
      (if done.length = 254 then ZstdPC.block+502 else ZstdPC.block+704) u m) :
    Result domain w t a s
      ((Zstd.weightsLoop Zstd.bitRead input table left first second budget).map (done ++ ·)) := by
  induction budget generalizing done left first second u m fuel with
  | zero =>
    rw [if_pos (by omega)] at hit
    rw [Zstd.weightsLoop,Option.map_none]
    exact ⟨fuel,u,m,state.toSaved,fun i away => written.outside i (by omega),hit⟩
  | succ k ih =>
    rw [if_neg (by omega)] at hit
    obtain ⟨entry,found,symbol,bits,bound⟩ := h.valid first index
    obtain ⟨v,read,path⟩ :=
      emit hit h state (written.tableAt (by omega) h.rows) index found symbol (by omega)
    have written' := written.push entry.symbol (by omega)
    have count : (done ++ [entry.symbol]).length = done.length+1 := by simp
    by_cases short : left < entry.bits
    · rw [if_pos short] at path
      obtain ⟨secondEntry,pending,weight,_⟩ := h.valid second other
      have result := finish path h read written' count (by omega) other pending weight
      rw [List.append_assoc] at result
      rw [lastPair found pending short,Option.map_some]
      exact result
    rw [if_neg short] at path
    have enough := Nat.le_of_not_lt short
    obtain ⟨j,r,next,back⟩ := turn path h read (written'.bytes (by omega) h) leftOk enough
      bits bound other (by omega)
    have suffix := Zstd.bitRead_bound input (left-entry.bits) entry.bits
    rw [← count] at next back
    rw [step found enough]
    exact ih (by omega) (by omega) other (by omega) written' next back

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
