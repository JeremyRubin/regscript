import Zstd.Sequence.StartLoads

/-! Local register equations keep word arithmetic separate from the
    signed loads and from the state used by the final-byte marker. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 50000

variable {domain : Nat → Prop} {u t v : Registers} {m : RAM}

theorem startByte.bound (u : Registers) (m : RAM) : startByte u m < 256 :=
  read_fits m 1 (startBase u m + (startSize u m - 1))

private theorem addSmall {x y : Nat} (h : x+y < 2^31) : rv.addWord x y = x+y := by
  change addw x y = _
  rw [addw, Nat.mod_eq_of_lt (by omega), sx, if_pos h]

private theorem logFields (op : Alu) (w : Registers) (x y z : Nat) :
    let r := logRegs op w x y z
    r 12 = op.signed 32 x ∧ r 11 = op.signed 32 y ∧ r 10 = op.signed 32 z ∧
    r 13 = op.addWord (op.plus (op.signed 32 y) (op.signed 32 x)) (op.signed 32 z) ∧
    r 15 = op.left (w 15) 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem signSmall {x : Nat} (small : x ≤ 9) : rv.signed 32 x = x := by
  change sx 32 x = x
  rw [sx, if_pos (by omega)]

private theorem sumSmall {x y z : Nat} (a : x ≤ 9) (b : y ≤ 9) (c : z ≤ 9) :
    rv.addWord (rv.plus y x) z = x+y+z := by
  rw [show rv.plus y x = y+x from Nat.mod_eq_of_lt (by omega), addSmall (by omega),
    Nat.add_comm y x]

private theorem spanSmall {n b : Nat} (bound : n ≤ 131072) (low : b < 8) :
    rv.addWord b (rv.left (n-1) 3) = (n-1)*8+b := by
  change rv.addWord b (slli (n-1) 3) = _
  rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), addSmall (by omega)]
  exact Nat.add_comm b ((n-1)*8)

private theorem logKept (op : Alu) (t : Registers) (x y z i : Nat) (free : i < 10 ∨ 17 < i) :
    logRegs op t x y z i = t i := by
  have other : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 15 ∧ i ≠ 16 := by omega
  simp only [logRegs, put, other, ↓reduceIte]

private theorem lastKept (op : Alu) (t : Registers) (x y i : Nat) (free : i < 10 ∨ 17 < i) :
    lastRegs op t x y i = t i := by
  have other : i ≠ 11 ∧ i ≠ 14 ∧ i ≠ 15 := by omega
  simp only [lastRegs, put, other, ↓reduceIte]

private theorem widthKept (u t : Registers) (m : RAM) (i : Nat) (free : i < 10 ∨ 17 < i) :
    widthRegs u t m i = t i := by
  rw [widthRegs, logKept _ _ _ _ _ i free, markerRegs, lastKept _ _ _ _ i free]
  rw [sizeRegs, put, if_neg (by omega), put, if_neg (by omega)]

private theorem freeStart (i : Nat) (free : i < 10 ∨ 17 < i) :
    i ≠ 14 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 := by omega

private theorem widthSame {i : Nat} (free : i < 10 ∨ 17 < i)
    (same : ∀ i, i ≠ 14 → i ≠ 16 → i ≠ 17 → v i = widthRegs u t m i) (x : Nat) :
    put v 15 x i = t i := by
  have ne := freeStart i free
  have eq : put v 15 x i = v i := if_neg ne.2.1
  exact eq.trans ((same i ne.1 ne.2.2.1 ne.2.2.2).trans (widthKept u t m i free))

private theorem valueSum {x y z : Nat} (a : x ≤ 9) (b : y ≤ 9) (c : z ≤ 9) :
    rv.addWord (rv.plus (rv.signed 32 y) (rv.signed 32 x)) (rv.signed 32 z) = x+y+z := by
  rw [signSmall a,signSmall b,signSmall c, sumSmall a b c]

/-- Keep the minus-one instruction abstract here. Reducing concrete
    modular addition would force evaluation of the symbolic cursor. -/
private theorem markerIndex (op : Alu) (t : Registers) (size base byte : Nat) :
    lastRegs op (put (put t 15 size) 11 1) base byte 15 = op.plus size (2^64-1) := rfl

private theorem indexLeft {n b value index : Nat} (bound : n ≤ 131072) (low : b < 256)
    (nz : b ≠ 0) (power : value = b.log2) (count : index = rv.left (n-1) 3) :
    rv.addWord value index = (n-1)*8 + b.log2 := by
  rw [power, count]
  exact spanSmall bound ((Nat.log2_lt nz).mpr low)

private theorem StartInput.left (h : StartInput domain u t m) (live : startSize u m ≠ 0)
    (nz : startByte u m ≠ 0) (power : v 14 = (startByte u m).log2)
    (same : v 15 = widthRegs u t m 15) :
    rv.addWord (v 14) (v 15) = startLeft u m := by
  have len := (logFields rv (markerRegs u t m) (readLE m 4 (u 10+12))
    (readLE m 4 (u 10+16)) (readLE m 4 (u 10+20))).2.2.2.2
  have index : markerRegs u t m 15 = startSize u m - 1 :=
    (markerIndex rv t (startSize u m) (startBase u m) (startByte u m)).trans (h.decrement live)
  have count := (same.trans len).trans (congrArg (fun x => rv.left x 3) index)
  exact indexLeft h.size (startByte.bound u m) nz power count

theorem StartInput.widthReady (h : StartInput domain u t m) (live : startSize u m ≠ 0)
    (nz : startByte u m ≠ 0) (power : v 14 = (startByte u m).log2)
    (same : ∀ i, i ≠ 14 → i ≠ 16 → i ≠ 17 → v i = widthRegs u t m i) :
    StartReady u t m (put v 15 (rv.addWord (v 14) (v 15))) := by
  have fields := logFields rv (markerRegs u t m) (readLE m 4 (u 10+12))
    (readLE m 4 (u 10+16)) (readLE m 4 (u 10+20))
  have ll := (same 12 (by decide) (by decide) (by decide)).trans (fields.1.trans (signSmall h.ll))
  have off := (same 11 (by decide) (by decide) (by decide)).trans (fields.2.1.trans (signSmall h.off))
  have ml := (same 10 (by decide) (by decide) (by decide)).trans (fields.2.2.1.trans (signSmall h.ml))
  have width := (same 13 (by decide) (by decide) (by decide)).trans
    (fields.2.2.2.1.trans (valueSum h.ll h.off h.ml))
  have left := h.left live nz power (same 15 (by decide) (by decide) (by decide))
  exact ⟨ll,off,ml,width,power,left,fun _ free => widthSame free same _⟩


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
