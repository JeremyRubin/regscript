import ZstdFseWireDistribution
import Zstd.Build.State
import ZstdFseReturn

/-! The builder's 112-byte frame sits immediately below the reader's
    208-byte frame. Its input is the reader's local signed halfword
    array. Its table must leave the committed input and log intact. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure BuilderSpace (domain : Nat → Prop) (w : Registers) : Prop where
  room : 320 ≤ w 2
  stack : Mapped domain 112 (w 2-320)
  above : w 2 ≤ w 11
  table : Mapped domain (4 * 2^(w 13)) (w 11)
  dest : w 11 + 4 * 2^(w 13) + 3 < 2^64
  cursor : w 10+16 ≤ w 11 ∨ w 11 + 4 * 2^(w 13) ≤ w 10
  logOut : w 12+4 ≤ w 11 ∨ w 11 + 4 * 2^(w 13) ≤ w 12

variable {domain : Nat → Prop} {w t z : Registers} {m b final : RAM} {counts : Array Int}

private theorem encoded_read (x : Nat) :
    Build.encoded (if x = 65535 then (-1 : Int) else Int.ofNat x) = x := by
  by_cases rare : x = 65535
  · rw [rare]; rfl
  rw [if_neg rare, Build.encoded, if_neg (by rw [Int.ofNat_eq_natCast]; omega)]
  rfl

private theorem BuilderInput.frequencies (call : BuilderInput domain w m t z b)
    (acc : Accounts w z (committedInput z b) counts) :
    Build.Frequencies (buildRegs z ZstdPC.readFse) (committedInput z b) counts.toList := by
  intro i f read
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  rw [Array.length_toList, acc.size] at lt
  rw [Array.getElem?_toList, acc.values i lt] at read
  rw [call.args.2.2.1, ← Option.some.inj read, encoded_read]

theorem BuilderInput.frame (call : BuilderInput domain w m t z b)
    (valid : Zstd.BuildFse.Valid (log w m) counts.toList)
    (acc : Accounts w z (committedInput z b) counts)
    (space : BuilderSpace domain w) (validLog : log w m ≤ w 13) :
    Build.Frame domain (buildRegs z ZstdPC.readFse) (log w m) counts.toList ∧
      Build.Frequencies (buildRegs z ZstdPC.readFse) (committedInput z b) counts.toList := by
  obtain ⟨table,depth,input,count,_⟩ := call.args
  have size : counts.toList.length = z 13 := by rw [Array.length_toList, acc.size]
  have frame : buildRegs z ZstdPC.readFse 2 = sp w := call.state.fixed.stack
  have := call.state.input.top
  have := call.state.input.fits 2
  have := valid.cap
  have := space.room
  have := space.above
  have := space.dest
  have := Nat.pow_le_pow_right (by decide : 0 < 2) validLog
  refine ⟨⟨valid, depth, count.trans size.symm, by omega, by omega, ?_, ?_, by omega, ?_,
    by omega, .inr (by omega), .inr (by omega), .inl (by omega)⟩, call.frequencies acc⟩
  · have stack : Build.sp (buildRegs z ZstdPC.readFse) = w 2 - 320 := by
      unfold Build.sp
      omega
    rw [stack]
    exact space.stack
  · exact fun i lo hi => space.table i (by omega) (by omega)
  · exact fun i lo hi => call.state.input.stack i (by omega) (by omega)

private theorem BuilderInput.untouched (call : BuilderInput domain w m t z b)
    (validLog : log w m ≤ w 13)
    (outside : Build.Outside (buildRegs z ZstdPC.readFse) (log w m) (committedInput z b) final)
    (i : Nat) (above : sp w ≤ i) (away : i < w 11 ∨ w 11 + 4 * 2^(w 13) ≤ i) :
    final i = committedInput z b i := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) validLog
  have frame : buildRegs z ZstdPC.readFse 2 = sp w := call.state.fixed.stack
  exact outside i (.inr (by omega)) (by rw [call.args.1]; omega)

theorem BuilderInput.intact (call : BuilderInput domain w m t z b)
    (space : BuilderSpace domain w) (validLog : log w m ≤ w 13)
    (h : ReaderInput domain w m)
    (outside : Build.Outside (buildRegs z ZstdPC.readFse) (log w m) (committedInput z b) final) :
    SpillsIntact w m final ∧ readLE final 8 (w 10) = z 21 ∧ readLE final 8 (w 10+8) = z 9 := by
  have := h.frame.top
  have := h.frame.above
  have := space.above
  have := space.cursor
  have keep := call.untouched validLog outside
  refine ⟨?_, (read_same _ _ ?_).trans call.cursor.1, (read_same _ _ ?_).trans call.cursor.2.1⟩
  · have spill := SpillsIntact.ofLoop h.logOut call.state.keep
    intro i lo hi
    rw [keep i (by omega) (by omega), committedInput.keep (by rw [call.state.cursor]; omega)]
    exact spill i lo hi
  · exact fun i lo hi => keep i (by omega) (by omega)
  · exact fun i lo hi => keep i (by omega) (by omega)

theorem BuilderInput.storedLog (call : BuilderInput domain w m t z b)
    (space : BuilderSpace domain w) (validLog : log w m ≤ w 13)
    (h : ReaderInput domain w m)
    (outside : Build.Outside (buildRegs z ZstdPC.readFse) (log w m) (committedInput z b) final)
    (separate : w 12+4 ≤ w 10 ∨ w 10+16 ≤ w 12) :
    readLE final 4 (w 12) = log w m := by
  have := h.frame.top
  have := h.logOut
  have := space.logOut
  refine (read_same _ _ ?_).trans (initRAM.stored w m (by omega))
  intro i lo hi
  rw [call.untouched validLog outside i (by omega) (by omega),
    committedInput.keep (by rw [call.state.cursor]; omega)]
  exact call.state.keep i (by omega)

/-- With the source disjoint from both stack frames and the three
    outputs, even the already consumed input bytes remain unchanged. -/
theorem BuilderInput.source (call : BuilderInput domain w m t z b)
    (space : BuilderSpace domain w) (validLog : log w m ≤ w 13)
    (h : ReaderInput domain w m)
    (outside : Build.Outside (buildRegs z ZstdPC.readFse) (log w m) (committedInput z b) final)
    (data : w 2 ≤ src w m ∨ src w m + size w m ≤ w 2-320)
    (dst : w 11 + 4 * 2^(w 13) ≤ src w m ∨ src w m + size w m ≤ w 11)
    (away : w 12+4 ≤ src w m ∨ src w m + size w m ≤ w 12)
    (cur : w 10+16 ≤ src w m ∨ src w m + size w m ≤ w 10) :
    ∀ i, src w m ≤ i → i < src w m + size w m → final i = m i := by
  intro i lo hi
  have := h.frame.top
  have := space.room
  have := Nat.pow_le_pow_right (by decide : 0 < 2) validLog
  have frame : buildRegs z ZstdPC.readFse 2 = sp w := call.state.fixed.stack
  have stack : i < Build.sp (buildRegs z ZstdPC.readFse) ∨ buildRegs z ZstdPC.readFse 2 ≤ i := by
    unfold Build.sp
    omega
  have localOut : i < sp w+14 ∨ sp w+120 ≤ i := by omega
  rw [outside i stack (by rw [call.args.1]; omega),
    committedInput.keep (by rw [call.state.cursor]; omega), call.state.keep i localOut,
    initRAM.keep w m i localOut (by omega)]
  exact saved.outside h.frame i (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
