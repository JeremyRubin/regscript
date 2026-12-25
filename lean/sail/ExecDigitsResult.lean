import ExecDigitsRead
import ExecDigitsCharge
import ExecDigitsBits
import ExecDigitsWrite

/-! After rs_source, reject missing or out-of-range inputs and insufficient
  work. A funded DIGITS call passes the extracted bytes to the shared
  writer. Only the meter changes outside the base frame. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure DigitsCode (code : List Insn) (start byte source writer : Nat) : Prop where
  read : DigitsRead code start byte source
  charge : DigitsCharge code start
  bits : DigitsBits code start
  store : DigitsWrite code start writer

namespace DigitsCode

open CSource.Charge
open WalkBatch (receipt bodyCost receipt_outside)

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v u : Registers} {m : RAM}
  {start pc byte source writer ptr : Nat} {hi lo off : UInt8} {work : Work} {xs : List UInt8}

theorem missing (code : DigitsCode (loadLinked text 0) start byte source writer)
    (byteCode : ByteCode (loadLinked text 0) start byte) (layout : Layout (loadLinked text 0) start)
    (image : Link.Image text) (active : ByteCaller domain v u pc m)
    (back : SourceOp.Back text domain s u (start+241) 0 m) :
    PolicyOp.Answer text domain s v pc m false := by
  obtain ⟨_, _, kept, zero, hit⟩ := back
  have next := code.read.branch image hit
  rw [if_pos zero] at next
  exact DigitsCharge.reject byteCode layout image next (active.keep kept (fun _ _ _ => rfl))

theorem run (code : DigitsCode (loadLinked text 0) start byte source writer)
    (byteCode : ByteCode (loadLinked text 0) start byte) (layout : Layout (loadLinked text 0) start)
    (image : Link.Image text) (active : ByteCaller domain v u pc m)
    (mapped : Mapped domain 1648 (base v)) (target : u 10 = v 10) (out : u 12 = base v+16)
    (high : readLE m 1 (base v+536) = hi.toNat)
    (low : readLE m 1 (base v+1566) = lo.toNat)
    (offset : readLE m 1 (base v+1568) = off.toNat)
    (back : SourceOp.Back text domain s u (start+241) 1 (SourceOp.output u ptr xs.length m))
    (borrow : SourceOp.Borrow domain (SourceOp.output u ptr xs.length m) ptr xs)
    (clear : SourceOp.MeterClear (u 10) ptr xs.length)
    (apart : ptr+xs.length ≤ base v ∨ v 2 ≤ ptr)
    (small : xs.length ≤ 520) (data : PolicyOp.VerifyMachine domain v m work) :
    let f := ReleaseDigitFields.decode hi lo
    if off.toNat+f.width.toNat*f.count > 8*xs.length ∨ work.remaining.toNat < f.count then
      ∃ a, (∀ i, i < base v ∨ v 2 ≤ i → a i = m i) ∧
        PolicyOp.Answer text domain s v pc a false
    else ∃ a w, (∀ i, i < base v ∨ v 2 ≤ i → a i = receipt v m (bodyCost work f.count) i) ∧
      Write text domain s v w pc writer (start+517) a (base v+536) ((List.range f.count).map
        fun i => (VM.field (VM.unsigned xs) (8*xs.length)
          (off.toNat + i*f.width.toNat) f.width.toNat).toUInt8) := by
  obtain ⟨_, t, kept, one, hit⟩ := back
  have next := code.read.branch image hit
  rw [one, if_neg (by decide)] at next
  let z := SourceOp.output u ptr xs.length m
  have := active.stack.top
  have := data.above
  have := borrow.room
  have same (i : Nat) (away : i < base v+16 ∨ base v+32 ≤ i) :
      SourceOp.output u ptr xs.length m i = m i := SourceOp.output.keep (by omega)
  have live : ByteCaller domain v t pc z :=
    ⟨active.keep kept (fun i lo _ => same i (by omega)), (kept 8 rfl).trans active.machine,
      (kept 9 rfl).trans active.dest, (kept 18 rfl).trans active.reader⟩
  have hold {i b : Nat} (above : base v+32 ≤ i) (h : readLE m 1 i = b) :
      readLE z 1 i = b :=
    (read_same _ _ (fun k lo _ => same k (by omega))).trans h
  have pointer : readLE z 8 (base v+16) = ptr ∧ readLE z 8 (base v+24) = xs.length := by
    rw [← out, show base v+24 = u 12+8 by omega]
    exact SourceOp.output.fields (by omega) (by omega)
  have charge := code.charge.run byteCode layout image next live mapped
    (hold (by omega) high) (hold (by omega) low) (hold (by omega) offset)
    pointer.1 pointer.2 small (data.keep (fun i lo _ => same i (by omega)))
  dsimp only
  split
  · rename_i bad
    rw [if_pos bad] at charge
    obtain ⟨a, eq, result⟩ := charge
    exact ⟨a, fun i away => (eq i away).trans (same i (by omega)), result⟩
  rename_i valid
  rw [if_neg valid] at charge
  obtain ⟨a, _, _, paid, frame, first, cursor, width, src, count, dst, stop, mask, eight, loop⟩ :=
    charge
  have input : SourceOp.Borrow domain a ptr xs := by
    unfold SourceOp.MeterClear at clear
    apply borrow.keep
    intro i lo hi
    exact (paid i (by omega)).trans (receipt_outside _ _ _ _ (by omega))
  obtain ⟨_, pos, cap, widthLo, widthHi⟩ := ReleaseDigitFields.bounds hi lo
  obtain ⟨_, _, r, ready, size, localWrite, digits, next⟩ :=
    code.bits.run image loop frame mapped first cursor width src count dst stop mask eight
      input apart small (Nat.le_of_not_gt (fun bad => valid (.inl bad))) widthLo widthHi pos cap
  obtain ⟨w, write⟩ := code.store.run image next ready (by
    rw [List.length_map, List.length_range]; exact size) digits
  refine ⟨r, w, ?_, write⟩
  intro i away
  rw [localWrite i (by omega), paid i away]
  simp only [receipt, storeLE, same i (by omega)]

end DigitsCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
