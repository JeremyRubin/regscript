import PushSlot
import SourceSlotRead

/-! The ordinary writer and reader agree on the first payload byte.
  Collapse the two separate byte stores of an inline length to one
  little-endian word, also used by a default bank's length table. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {v w : Registers} {push fuel pc pool ptr len i dest lengths : Nat}
  {b : ReleaseDirectory.Bank}

def header (lengths i dest : Nat) := if lengths = 0 then dest else lengths + 2 * i

def lengthRAM (m : RAM) (b : ReleaseDirectory.Bank) (lengths i dest len : Nat) :=
  if fixedWidth lengths b = 1 then m else storeLE m 2 (header lengths i dest) len

theorem lengthRAM.keep {k : Nat}
    (away : fixedWidth lengths b = 1 ∨ k < header lengths i dest ∨ header lengths i dest+2 ≤ k) :
    lengthRAM m b lengths i dest len k = m k := by
  unfold lengthRAM
  split
  · rfl
  exact store_outside _ _ _ _ _ (by omega)

structure LengthCode (code : List Insn) (push : Nat) : Prop where
  table : ∀ op w, runSegment code op 5 (push+50) w =
    let t := put w 11 (op.left (w 11) 32)
    let t := put t 11 (op.right (t 11) 31)
    let t := put t 11 (op.plus (w 14) (t 11))
    .write 2 (op.plus (t 11) 0) (op.half (w 13)) (.tail (address (push+60)) t)
  fixed : ∀ op w, runSegment code op 1 (push+55) w =
    if w 16 ≠ 0 then .tail (address (push+60)) w else .tail (address (push+56)) w
  inline : ∀ op w, runSegment code op 4 (push+56) w =
    let t := put w 11 (op.right (w 13) 8)
    .write 1 (op.plus (w 10) 0) (op.byte (w 13)) <|
    .write 1 (op.plus (w 10) 1) (op.byte (t 11)) <|
      .tail (address (push+60)) (put t 10 (op.plus (w 10) 2))

structure Payload (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (pool ptr len target : Nat) : Prop extends Frame domain v w pc m where
  bankPtr : w 8 = pool
  slot : w 10 = target
  data : w 12 = ptr
  size : w 13 = len

private theorem twoBytes (m : RAM) (dest len : Nat) :
    storeLE (storeLE m 1 dest (rv.byte len)) 1 (dest+1) (rv.byte (rv.right len 8)) = storeLE m 2 dest len := by
  funext k
  change storeLE _ 1 _ ((len >>> 8) % 256) k = _
  rw [Nat.shiftRight_eq_div_pow]
  have eq (x : Nat) : (x%256).toUInt8 = x.toUInt8 := by apply UInt8.toNat_inj.mp; simp
  by_cases low : k = dest
  · simp only [storeLE, low, if_neg (show dest ≠ dest+1 by omega), ↓reduceIte]
    exact eq len
  simp only [storeLE, if_neg low, eq]

theorem LengthCode.putLength (code : LengthCode (loadLinked text 0) push)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if lengths = 0 then push+55 else push+50) w m)
    (fields : Located domain v w pc m pool ptr len lengths i dest b)
    (small : i < 520000) (size : len < 65536)
    (room : fixedWidth lengths b ≠ 1 → header lengths i dest + 2 < 2^64)
    (away : ∀ k, base v ≤ k → k < v 2 →
      fixedWidth lengths b = 1 ∨ k < header lengths i dest ∨ header lengths i dest+2 ≤ k) :
    ∃ f t, Payload domain v t pc (lengthRAM m b lengths i dest len)
        pool ptr len (SourceOp.payloadPtr b lengths dest) ∧
      Link.AtPC text domain s f (push+60) t (lengthRAM m b lengths i dest len) := by
  have frame : Frame domain v w pc (lengthRAM m b lengths i dest len) :=
    fields.keep (Preserved.refl _) fun k lo hi => lengthRAM.keep (away k lo hi)
  by_cases noTable : lengths = 0
  · rw [if_pos noTable] at hit
    have next := code.fixed rv w
    rw [fields.fixedEq] at next
    by_cases exactWidth : b.stride = b.width
    · have fixed : fixedWidth lengths b = 1 := by simp [fixedWidth, noTable, exactWidth]
      rw [if_pos (by omega)] at next
      have reached := hit.then_tail image (by decide) next
      rw [show SourceOp.payloadPtr b lengths dest = dest by simp [SourceOp.payloadPtr, exactWidth]]
      refine ⟨fuel+1, w, ⟨frame, fields.bankPtr, fields.slot, fields.data, fields.size⟩, ?_⟩
      rw [lengthRAM, if_pos fixed]
      exact reached
    have varWidth : fixedWidth lengths b = 0 := by simp [fixedWidth, noTable, exactWidth]
    rw [if_neg (by omega)] at next
    have reached := hit.then_tail image (by decide) next
    have bound := room (by omega)
    rw [header, if_pos noTable] at bound
    let t := put (put w 11 (rv.right len 8)) 10 (dest+2)
    rw [show SourceOp.payloadPtr b lengths dest = dest+2 by simp [SourceOp.payloadPtr, noTable, exactWidth]]
    refine ⟨fuel+1+4, t, ⟨(frame.write 11 _ (by decide)).write 10 _ (by decide),
      fields.bankPtr, rfl, fields.data, fields.size⟩, ?_⟩
    apply reached.then_segment image (by decide)
    rw [code.inline, fields.slot, fields.size,
      show rv.plus dest 0 = dest from Nat.mod_eq_of_lt (by omega),
      show rv.plus dest 1 = dest+1 from Nat.mod_eq_of_lt (by omega),
      show rv.plus dest 2 = dest+2 from Nat.mod_eq_of_lt (by omega),
      lengthRAM, if_neg (by omega), header, if_pos noTable, ← twoBytes]
    exact Link.Reaches.store rfl (.store rfl (.tail _ _ _ _))
  rw [if_neg noTable] at hit
  have varWidth : fixedWidth lengths b = 0 := by simp [fixedWidth, noTable]
  have bound := room (by omega)
  rw [header, if_neg noTable] at bound
  have twice : rv.right (rv.left i 32) 31 = 2 * i := by
    simp only [rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  let t := put (put (put w 11 (rv.left i 32)) 11 (2 * i)) 11 (lengths+2 * i)
  rw [show SourceOp.payloadPtr b lengths dest = dest by simp [SourceOp.payloadPtr, noTable]]
  refine ⟨fuel+5, t, ⟨((frame.write 11 _ (by decide)).write 11 _ (by decide)).write
    11 _ (by decide), fields.bankPtr, fields.slot, fields.data, fields.size⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.table, fields.indexEq, fields.table, fields.size,
    show rv.half len = len from Nat.mod_eq_of_lt size,
    lengthRAM, if_neg (by omega), header, if_neg noTable]
  simp only [put, ↓reduceIte, twice,
    show rv.plus lengths (2 * i) = lengths+2 * i from Nat.mod_eq_of_lt (by omega),
    show rv.plus (lengths+2 * i) 0 = lengths+2 * i from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
