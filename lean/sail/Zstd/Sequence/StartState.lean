import ZstdBlockReturn

/-! State just after the last sequence table. The input cursor and
    log values describe the remaining bitstream and the initial states. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

def startSize (u : Registers) (m : RAM) := readLE m 8 (sp u+200)
def startBase (u : Registers) (m : RAM) := readLE m 8 (sp u+192)
def startByte (u : Registers) (m : RAM) := readLE m 1 (startBase u m + (startSize u m-1))
def startLeft (u : Registers) (m : RAM) := (startSize u m-1)*8 + (startByte u m).log2
def startWidth (u : Registers) (m : RAM) :=
  readLE m 4 (u 10+12) + readLE m 4 (u 10+16) + readLE m 4 (u 10+20)

def startExit (u : Registers) (m : RAM) :=
  if startSize u m = 0 ∨ startByte u m = 0 ∨ startLeft u m < startWidth u m then 502 else 825

def startFlag (u : Registers) (m : RAM) := storeLE m 1 (u 10+36) 1

def startSpills (u t : Registers) (m : RAM) :=
  storeLE (storeLE (startFlag u m) 8 (sp u+48) (t 19)) 8 (sp u+56) (t 21)

def startRAM (u t : Registers) (m : RAM) :=
  if startSize u m = 0 then startFlag u m
  else storeLE (startSpills u t m) 8 (sp u+88) (startBase u m)

structure StartInput (domain : Nat → Prop) (u t : Registers) (m : RAM) : Prop
    extends Stack domain u, Fixed u t where
  frame : t 18 = u 10
  above : u 2 ≤ u 10
  header : Mapped domain 37 (u 10)
  data : u 10+37 ≤ startBase u m
  range : startBase u m + startSize u m < 2^64
  mappedBytes : Mapped domain (startSize u m) (startBase u m)
  size : startSize u m ≤ 131072
  ll : readLE m 4 (u 10+12) ≤ 9
  off : readLE m 4 (u 10+16) ≤ 9
  ml : readLE m 4 (u 10+20) ≤ 9

structure StartReady (u t : Registers) (m : RAM) (v : Registers) : Prop where
  ll : v 12 = readLE m 4 (u 10+12)
  off : v 11 = readLE m 4 (u 10+16)
  ml : v 10 = readLE m 4 (u 10+20)
  width : v 13 = startWidth u m
  marker : v 14 = (startByte u m).log2
  left : v 15 = startLeft u m
  same : ∀ i, i < 10 ∨ 17 < i → v i = t i

variable {domain : Nat → Prop} {u t : Registers} {m : RAM}

theorem StartReady.align {v : Registers} (ready : StartReady u t m v) :
    v 14 % 8 = startLeft u m % 8 := by
  rw [ready.marker, startLeft]
  omega

theorem StartInput.cursor (h : StartInput domain u t m) :
    readLE (startSpills u t m) 8 (sp u+192) = startBase u m := by
  have := h.above
  have := h.top
  apply read_same
  intro i lo hi
  unfold startSpills startFlag
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]

theorem startRAM.outside (u t : Registers) (m : RAM) (i : Nat)
    (localMem : i < sp u+48 ∨ sp u+64 ≤ i) (base : i < sp u+88 ∨ sp u+96 ≤ i)
    (flag : i ≠ u 10+36) : startRAM u t m i = m i := by
  unfold startRAM startSpills startFlag
  split
  · rw [store_outside _ _ _ _ _ (by omega)]
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem StartInput.headerRead (h : StartInput domain u t m) {n : Nat} (bound : n+4 ≤ 36) :
    Mapped domain 4 (u 10+n) ∧
      readLE (startRAM u t m) 4 (u 10+n) = readLE m 4 (u 10+n) := by
  have := h.top
  have := h.above
  refine ⟨fun i lo hi => h.header i (by omega) (by omega), ?_⟩
  exact read_same _ _ (fun i lo hi => startRAM.outside u t m i (by omega) (by omega) (by omega))

theorem StartInput.byteRead (h : StartInput domain u t m) (live : startSize u m ≠ 0) :
    let p := startBase u m + (startSize u m-1)
    Mapped domain 1 p ∧ readLE (startRAM u t m) 1 p = startByte u m := by
  have := h.top
  have := h.above
  have := h.data
  dsimp only
  refine ⟨fun i lo hi => h.mappedBytes i (by omega) (by omega), ?_⟩
  exact read_same _ _ (fun i lo hi => startRAM.outside u t m i (by omega) (by omega) (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
