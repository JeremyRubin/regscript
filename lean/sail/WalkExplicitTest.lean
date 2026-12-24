import WalkExplicitTestCode

/-! Recover the split of a full unsigned code word from the sign
  extended load, shifts and store. Count the occupied cursors first. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v r w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {origin len site fuel pc addr workspace n i j used left : Nat}
  {hdr : Compute.Header} {xs ys tail : ReleaseDirectory.Wire} {program : List UInt8}
  {ids : List UInt8} {banks : List ReleaseDirectory.Bank} {bank : ReleaseDirectory.Bank}
  {raw cap cursors width stride count : Nat}

private theorem capValues (op : Alu) (w : Registers) (cap : Nat) :
    let t := put (capPtr op w) 10 (op.signed 32 cap)
    Restores w t ∧ capPtr op w 10 = op.plus (w 2) (op.plus 16384 2008) ∧
    t 10 = op.signed 32 cap := by
  refine ⟨?_, rfl, rfl⟩
  intro k _ quiet
  have free : k ≠ 10 := by simp [volatile] at quiet; omega
  simp only [capPtr, put, free, ↓reduceIte]

theorem BankTest.nonempty (code : BankTest (loadLinked text 0) site) (image : Link.Image text)
    (bounds : FieldBounds domain v origin len) (sp : w 2 = v 2)
    (hit : Link.AtPC text domain s fuel (site-243) w m) (loaded : readLE m 4 (v 2+18392) = cap) :
    ∃ t, Link.AtPC text domain s (fuel+5) (if cap = 0 then site+135 else site-238) t m ∧
      Restores w t := by
  obtain ⟨saved, offset, value⟩ := capValues rv w cap
  have := bounds.room
  have ptr : rv.plus (capPtr rv w 10) 0 = v 2+18392 := by
    rw [offset, sp]; simp only [rv, add]; omega
  have zero : rv.signed 32 cap = 0 ↔ cap = 0 := by
    simp only [rv, sx]
    split <;> omega
  refine ⟨_, ?_, saved⟩
  apply hit.then_segment image (by decide)
  rw [code.capacity, ptr]
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) loaded ?_
  simp only [value, zero]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem splitRaw (fits : raw < 2^32) :
    rv.shift (rv.signed 32 raw) 12 = raw / 4096 ∧
    rv.low (rv.right (rv.left (rv.signed 32 raw) 52) 52) = raw % 4096 := by
  simp only [rv, srlw, sx, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show 2^(12%32) = 4096 from rfl, show 2^52 = 4503599627370496 from rfl]
  split <;> split <;> omega

private theorem cursorValues (op : Alu) (w : Registers) (raw count : Nat)
    (regs : BankRegs v w i left) :
    let t := cursorRegs op w raw count
    BankSaved w t ∧ BankRegs v t i left ∧ t 10 = count ∧
      t 19 = op.shift (op.signed 32 raw) 12 ∧ t 12 = op.subWord 255 count ∧
      t 11 = op.right (op.left (op.signed 32 raw) 52) 52 := by
  refine ⟨?_, ⟨regs.index, regs.remaining, regs.cursorBase, regs.slot, regs.limit, regs.array,
    regs.range, regs.arena⟩, rfl, rfl, ?_, rfl⟩
  · intro k quiet free
    have scratch : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 := by simp [volatile] at quiet; omega
    simp at free
    simp only [cursorRegs, put, scratch, free, ↓reduceIte]
  exact congrArg (fun x => op.subWord x count) regs.limit

def maskedRAM (v : Registers) (m : RAM) (raw : Nat) :=
  storeLE m 4 (v 2+10560) (raw % 4096)

theorem BankTest.space (code : BankTest (loadLinked text 0) site) (image : Link.Image text)
    (args : TableArgs domain v w) (bounds : FieldBounds domain v origin len)
    (hit : Link.AtPC text domain s fuel (site-238) w m) (regs : BankRegs v w i left)
    (loaded : readLE m 4 (v 2+10560) = raw) (amount : readLE m 4 (v 2+9736) = count)
    (small : count ≤ 255) :
    ∃ t, Link.AtPC text domain s (fuel+8)
        (if 255 < count + raw / 4096 then site+135 else site-230) t (maskedRAM v m raw) ∧
      BankSaved w t ∧ BankRegs v t i left ∧ t 10 = count ∧ t 19 = raw / 4096 := by
  obtain ⟨saved, keep, size, high, room, low⟩ := cursorValues rv w raw count regs
  have := bounds.room
  have fits : raw < 2^32 := loaded ▸ read_fits m 4 (v 2+10560)
  obtain ⟨requested, masked⟩ := splitRaw fits
  have delta : rv.subWord 255 count = 255-count := by
    simp only [rv, subw, sx]; split <;> omega
  have test : 255-count < raw / 4096 ↔ 255 < count + raw / 4096 := by omega
  rw [requested] at high
  refine ⟨_, ?_, saved, keep, size, high⟩
  apply hit.then_segment image (by decide)
  rw [code.cursors, args.baseAddress,
    show rv.plus (v 2+9728) 832 = v 2+10560 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) 8 = v 2+9736 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) loaded ?_
  refine Link.Reaches.load (fun k lo hi => bounds.stack k (by omega) (by omega)) amount ?_
  dsimp only
  simp only [low, high, room, delta, test]
  refine Link.Reaches.store masked ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
