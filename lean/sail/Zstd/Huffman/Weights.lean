import Zstd.Huffman.WeightsLoop
import Zstd.Huffman.WeightInit

/-! Execute both initial fields and the entire alternating stream.
    The output is the exact list consumed by the shared histogram. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Weights

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {w t u v : Registers} {a m b : RAM} {input : ByteArray}
  {table : Zstd.Table} {s : Cpu} {left first second n fuel : Nat} {e : Zstd.Entry}
  {done : List Nat}

private theorem markerBound (ok : Zstd.startBits input = some left) :
    left ≤ 8 * input.size := by
  by_cases short : input.size-1 < input.size
  · let x := input[input.size-1]
    have present : input[input.size-1]? = some x := getElem?_pos input _ short
    by_cases zero : x = 0
    · simp only [Zstd.startBits,present,bind,Option.bind_some,guard,if_neg (show ¬ x ≠ 0 from fun ne => ne zero)] at ok
      cases ok
    have nz : x.toNat ≠ 0 := fun eq => zero (UInt8.toNat_inj.mp eq)
    have bound : x.toNat.log2 < 8 := (Nat.log2_lt nz).mpr x.toNat_lt
    simp [Zstd.startBits,present,guard,zero] at ok
    omega
  rw [Zstd.startBits,getElem?_neg input _ short] at ok
  cases ok

private theorem initialState (kept : WeightKept w t m u a)
    (data : u 10 = source t input)
    (init : WeightInitial u v input left table.log) (enough : 2*table.log ≤ left) :
    State w t v input (left-2*table.log) (Zstd.bitRead input (left-table.log) table.log)
      (Zstd.bitRead input (left-2*table.log) table.log) 0 := by
  have start : Saved w t u := by
    refine ⟨kept.toFixed,?_,kept.out⟩
    intro i live ne
    simp [Live] at live
    exact kept.keptRegs i (by simp [volatile]; omega) (by omega) ne
  have saved : Saved w t v := start.keep (by
    intro i live
    simp [Live] at live
    exact init.kept i (by simp [live]))
  have first := init.first
  have second := init.second
  rw [Zstd.field,guard,if_pos (by omega)] at first second
  have current : Zstd.bitRead input (left-table.log) table.log = v 6 :=
    congrArg Prod.fst (Option.some.inj first)
  have pending : Zstd.bitRead input (left-table.log-table.log) table.log = v 16 :=
    congrArg Prod.fst (Option.some.inj second)
  rw [Nat.sub_sub,← Nat.two_mul] at pending
  exact ⟨⟨saved,init.data.trans data,init.remaining,pending.symm,init.index,init.threshold,
    init.table.trans (congrArg (· + 472) kept.stack),
    init.weights.trans (congrArg (· + 212) kept.stack),init.limit,init.step⟩,current.symm⟩

theorem run (hit : Link.AtPC Verifier.text domain s fuel (ZstdPC.block+519) u a)
    (h : Input domain w) (kept : WeightKept w t m u a)
    (ready : WeightTable w t m a table input) (valid : Valid table)
    (marker : Zstd.startBits input = some left) (enough : 2*table.log ≤ left)
    (data : u 10 = source t input) (pos : u 13 = left)
    (width : u 14 = 2*table.log) (depth : u 16 = table.log) (shift : u 12 = left%8)
    (work : t 20+5120 < 2^64) (above : w 2 ≤ w 11) (start : w 11 ≤ t 22)
    (stop : t 22+t 23 ≤ w 11+w 12) (fits : t 21 ≤ t 23) (small : t 21 < 128) :
    Result domain w t a s (Zstd.weightsLoop Zstd.bitRead input table (left-2*table.log)
      (Zstd.bitRead input (left-table.log) table.log)
      (Zstd.bitRead input (left-2*table.log) table.log) 254) := by
  have out : t 13 < 2^64 := by
    obtain ⟨_,_,regs,_⟩ := hit
    obtain ⟨word,value,_⟩ := regs.gprs ⟨25,by decide⟩
    change word.toNat = u 26 at value
    rw [← kept.out,← value]
    exact word.isLt
  have layout : Layout domain w t a input table :=
    ⟨h,kept.frame,kept.limit,out,work,above,start,stop,fits,small,ready.short,
      ready.bytes,ready.rows,ready.small,valid⟩
  have := h.top
  have := h.fits 2
  have := h.range
  have := kept.stack
  have := layout.sourceBounds
  have := ready.short
  have length := markerBound marker
  obtain ⟨k,v,init,entered⟩ := zstdWeightInit hit data pos width depth shift enough
    ready.small length (by omega) (by omega) layout.bytes layout.sourceMapped (by omega)
  have state := initialState (table := table) kept data init enough
  have result := loop layout 254 (by decide : ([] : List Nat).length+254 = 254)
    (show left-2*table.log ≤ 8 * input.size by omega)
    (Zstd.bitRead_bound input (left-table.log) table.log)
    (Zstd.bitRead_bound input (left-2*table.log) table.log)
    (Written.empty w a) state entered
  rw [show (fun ws : List Nat => [] ++ ws) = id from rfl,Option.map_id] at result
  exact result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Weights
