import Zstd.Sequence.LiteralSpan

/-! Memory observed after the literal part of a command. The zero case
    only records the length for the match. RLE consumes no source bytes
    and keeps the pointer to the repeated byte. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxHeartbeats 300000

variable {domain : Nat → Prop} {w : Registers} {a : RAM} {base pos n src tag : Nat}

private theorem literalData.outside (w : Registers) (a : RAM) (dst src n tag i : Nat)
    (spill : i < w 2+8 ∨ w 2+16 ≤ i) (pointer : i < w 2+96 ∨ w 2+104 ≤ i)
    (output : i < dst ∨ dst+n ≤ i) :
    literalData w a dst src n tag i = copyDispatchRAM a (w 2) n dst i := by
  unfold literalData
  split
  · exact copyRawRAM.outside _ _ _ _ _ i spill pointer output
  exact if_neg (by omega)

theorem LiteralSpan.outside (_span : LiteralSpan domain w a base pos n src tag) (i : Nat)
    (spill : i < w 2+8 ∨ w 2+16 ≤ i) (dispatch : i < w 2+24 ∨ w 2+40 ≤ i)
    (pointer : i < w 2+96 ∨ w 2+104 ≤ i) (count : i < w 2+108 ∨ w 2+112 ≤ i)
    (output : i < base+pos ∨ base+pos+n ≤ i) :
    literalRAM w a (base+pos) src n tag i = a i := by
  unfold literalRAM
  split
  · exact store_outside _ _ _ _ _ (by omega)
  rw [store_outside _ _ _ _ _ count, literalData.outside _ _ _ _ _ _ i spill pointer output]
  exact copyDispatchRAM.outside _ _ _ _ i dispatch

theorem LiteralSpan.high (span : LiteralSpan domain w a base pos n src tag) :
    readLE (literalRAM w a (base+pos) src n tag) 8 (w 2+32) = n*2^32 := by
  have := span.target
  unfold literalRAM
  split
  · subst n
    exact copyCountRAM.count _ _ (by decide)
  refine (read_same _ _ ?_).trans (copyDispatchRAM.count a _ (base+pos) span.small)
  intro i lo hi
  rw [store_outside _ _ _ _ _ (by omega)]
  exact literalData.outside _ _ _ _ _ _ i (by omega) (by omega) (by omega)

theorem LiteralSpan.read (span : LiteralSpan domain w a base pos n src tag)
    (i : Nat) (inside : i < n) :
    literalRAM w a (base+pos) src n tag (base+pos+ i) = a (src + if tag = 0 then i else 0) := by
  have := span.target
  have := span.data
  rw [literalRAM, if_neg (by omega), store_outside _ _ _ _ _ (by omega), literalData]
  split
  · rw [copyRawRAM, store_outside _ _ _ _ _ (by omega), Link.moveBytes.read i inside,
      store_outside _ _ _ _ _ (by omega)]
    exact copyDispatchRAM.outside _ _ _ _ _ (by omega)
  rw [Link.fillBytes, if_pos (by omega)]
  simp

theorem LiteralSpan.pointer (span : LiteralSpan domain w a base pos n src tag) :
    readLE (literalRAM w a (base+pos) src n tag) 8 (w 2+96) =
      src + (if tag = 0 then n else 0) := by
  have := span.target
  have bound := span.bound
  unfold literalRAM
  split
  · subst n
    simp only [ite_self,Nat.add_zero]
    exact (read_same _ _ (fun _ lo hi => store_outside _ _ _ _ _ (by omega))).trans span.source
  rw [read_same (other := literalData w a (base+pos) src n tag) _ _
    (fun _ lo hi => store_outside _ _ _ _ _ (by omega)), literalData]
  split
  · rename_i raw
    rw [if_pos raw] at bound
    exact read_store _ _ _ _ bound
  refine (read_same _ _ ?_).trans ((copyDispatchRAM.source a _ n (base+pos)).trans span.source)
  exact fun _ lo hi => if_neg (by omega)

theorem LiteralSpan.remaining (span : LiteralSpan domain w a base pos n src tag)
    (count : readLE a 4 (w 2+108) = w 24) :
    readLE (literalRAM w a (base+pos) src n tag) 4 (w 2+108) = w 24-n := by
  have := span.lowCount
  unfold literalRAM
  split
  · subst n
    exact (read_same _ _ (fun _ lo hi => store_outside _ _ _ _ _ (by omega))).trans count
  exact read_store _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
