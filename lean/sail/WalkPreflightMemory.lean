import WalkCallFrame
import WalkScanChanges

/-! A scan step can restore an enclosing range. Keep a copy of the
  whole wire in the memory relation so the caller can recover any
  valid active slice without assuming the next reader is ready. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan

variable {domain : Nat → Prop} {v w t : Registers} {pc p len pos start d addr table origin : Nat}
  {m a z : RAM} {wire bs : List UInt8} {fs : List Saved} {b : UInt8}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
  {size ptr value : Nat}

structure Args (v w : Registers) : Prop where
  sp : w 2 = v 2
  machine : w 10 = v 10
  state : w 12 = v 12

theorem Args.changes (args : Args v w) (same : ScanChanges w a m) : ScanChanges v a m := by
  unfold ScanChanges at same
  rw [args.sp, args.state] at same
  exact same

structure Region (domain : Nat → Prop) (v : Registers) (size ptr : Nat) : Prop where
  fits : ptr+size ≤ 2^64
  mapped : Mapped domain size ptr
  stack : ptr+size ≤ v 2-4000 ∨ v 2 ≤ ptr
  state : ptr+size ≤ v 12 ∨ v 12+472 ≤ ptr

structure Cell (domain : Nat → Prop) (v : Registers) (m : RAM) (size ptr value : Nat) : Prop
    extends Region domain v size ptr where
  read : readLE m size ptr = value

theorem Region.keep (r : Region domain v size ptr) (same : ScanChanges v a m) :
    ∀ i, ptr ≤ i → i < ptr+size → a i = m i := by
  have := r.stack
  have := r.state
  exact fun i lo hi => same i (by omega) (by omega) (by omega)

theorem Cell.bank (c : Cell domain v m size ptr value) (args : Args v w)
    (same : ScanChanges v a m) : Bank.Cell domain w a size ptr value := by
  refine ⟨c.fits, c.mapped, ?_, ?_, (read_same _ _ (c.keep same)).trans c.read⟩
  · rw [args.sp]; exact c.stack
  rw [args.state]; have := c.state; omega

structure Source (domain : Nat → Prop) (v : Registers) (p addr : Nat) (bytes : List Nat)
    (wire : List UInt8) (m : RAM) : Prop where
  wireAt : Region domain v wire.length p
  byte : ∀ i b, wire[i]? = some b → readLE m 1 (p + i) = b.toNat
  bound : wire.length < 2^32
  nonnull : p ≠ 0
  rom : Constants domain v addr bytes m
  rodata : addr+bytes.length ≤ v 12 ∨ v 12+472 ≤ addr
  room : 4000 ≤ v 2
  stack : Mapped domain 4000 (v 2-4000)
  state : Stack domain v
  apart : v 12+472 ≤ v 2-4000 ∨ v 2 ≤ v 12
  ordinals : Ordinals v
  ordinal : Mapped domain 1 (v 10+64)
structure Memory (domain : Nat → Prop) (v : Registers) (p addr : Nat) (bytes : List Nat)
    (wire : List UInt8) (m : RAM) : Prop extends Source domain v p addr bytes wire m where
  data : readLE m 8 (v 12) = p

theorem Memory.constants (mem : Memory domain v p addr bytes wire m) (args : Args v w)
    (same : ScanChanges v a m) : Constants domain w addr bytes a := by
  have := mem.rom.stack
  have := mem.rodata
  refine ⟨⟨mem.rom.mapped, ?_⟩, mem.rom.covers, by rw [args.sp]; exact mem.rom.stack,
    by rw [args.state]; exact mem.rom.cursor⟩
  intro i lo
  exact (same _ (by omega) (by omega) (by omega)).trans (mem.rom.bytes i lo)

theorem Memory.caller (mem : Memory domain v p addr bytes wire m) (args : Args v w)
    (fits : ∀ i, w i < 2^64) (link : w 1 = address pc) (length : len ≤ wire.length) :
    Caller domain w pc p len := by
  have := mem.apart
  have := mem.wireAt.stack
  refine ⟨fits, link, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [args.sp]; exact mem.room
  · rw [args.sp]; exact mem.stack
  · rw [args.state]; exact fun i lo hi => mem.state.mapped i lo (by omega)
  · exact fun i lo hi => mem.wireAt.mapped i lo (by omega)
  · rw [args.state, args.sp]; omega
  rw [args.sp]; omega

theorem Memory.input (mem : Memory domain v p addr bytes wire m) (args : Args v w)
    (same : ScanChanges v a m) (state : ScanState w a ⟨pos, len, fs⟩)
    (ok : Valid wire.length ⟨pos, len, fs⟩) :
    OperandReader (w 12) p len a (Native.rangeBytes wire pos len) := by
  have bounds : pos ≤ len ∧ len ≤ wire.length := ok.window
  have := mem.wireAt.fits
  have := mem.wireAt.state
  have := mem.state.room
  have := mem.bound
  have := mem.apart
  have length : (Native.rangeBytes wire pos len).length = len-pos := by
    simp only [Native.rangeBytes, List.length_take, List.length_drop]
    omega
  have cursor : len-(Native.rangeBytes wire pos len).length = pos := by omega
  refine ⟨by rw [args.state]; omega, by omega, by rw [args.state]; omega,
    by omega, ?_, state.limit, state.cursor.trans cursor.symm, ?_⟩
  · rw [args.state]
    exact (read_same _ _ fun i lo hi => same i (by omega) (by omega) (by omega)).trans mem.data
  intro i b found
  have bound : i < (Native.rangeBytes wire pos len).length := List.getElem?_eq_some_iff.mp found |>.choose
  have original : wire[pos + i]? = some b := by
    unfold Native.rangeBytes at found
    rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop] at found
    exact found
  rw [cursor, Nat.add_assoc]
  exact (read_same _ _ fun j lo hi => mem.wireAt.keep same j (by omega) (by omega)).trans
    (mem.byte _ _ original)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
