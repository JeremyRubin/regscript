import VerifierFetch
import ZstdTableVerifier
import ZstdTableEntry
import ZstdTableConstants

/-! In compressed mode sequence_table tail-calls read_fse with the
  caller's return address. Both limits come from the mapped release
  image at the selected table index. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure ReaderCall (w t : Registers) : Prop where
  kept : Preserved w t
  input : t 10 = w 11
  table : t 11 = w 12
  log : t 12 = logAddress w
  max : t 13 = maxLog (w 13)
  size : t 14 = alphabet (w 13)

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m : RAM} {fuel : Nat}

theorem signedSmall {x : Nat} (bound : x ≤ 53) : rv.signed 32 x = x := by
  change sx 32 x = _
  rw [sx, if_pos (by omega)]

theorem params (i : Nat) :
    alphabet i ≤ 53 ∧ maxLog i ≤ 53 ∧ defaultLog i ≤ 53 ∧ defaultSize i ≤ 53 ∧
      defaultData i < 2^64 := by
  unfold maxLog defaultLog defaultSize defaultData alphabet
  split <;> split <;> decide

theorem ptrPlus {base i : Nat} (small : base ≤ 0x1bdb0) (idx : i < 3) :
    rv.plus base (i*4) = base + i*4 ∧ rv.plus (base + i*4) 0 = base + i*4 :=
  ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

private theorem limitValues (op : Alu) (w : Registers) :
    limits op w 10 = op.plus (op.plus 0x1c000 (2^64-0x274)) (w 16) ∧
    limits op w 16 = op.plus (op.plus 0x1c000 (2^64-0x280)) (w 16) := ⟨rfl,rfl⟩

private theorem readerValues (op : Alu) (w : Registers) (log size x : Nat) :
    let r := put (reader op w log size) 6 x
    r 10 = op.plus (w 11) 0 ∧ r 11 = op.plus (w 12) 0 ∧ r 12 = op.plus (w 15) 0 ∧
    r 13 = op.signed 32 log ∧ r 14 = op.signed 32 size := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem entered (hit : Link.AtPC text domain s fuel ZstdPC.table w m)
    (mode : w 14 = 2) (idx : w 13 < 3) (rom : Constants domain m (w 13)) :
    Link.AtPC text domain s (fuel+18) (ZstdPC.table+44)
      (reader rv (limits rv (upper w)) (maxLog (w 13)) (alphabet (w 13))) m := by
  have start := zstd_sequence_table.higher verifier_image hit (by omega) (by omega)
  rw [if_neg (by omega)] at start
  have load := start.then_tail verifier_image (by decide) (zstd_sequence_table.bounds _ _)
  obtain ⟨hi, lo⟩ := limitValues rv (upper w)
  have off : upper w 16 = w 13*4 := enter.offset idx
  obtain ⟨p, p0⟩ := ptrPlus (base := 0x1bd8c) (by decide) idx
  obtain ⟨q, q0⟩ := ptrPlus (base := 0x1bd80) (by decide) idx
  rw [off, show rv.plus 0x1c000 (2^64-0x274) = 0x1bd8c from rfl, p] at hi
  rw [off, show rv.plus 0x1c000 (2^64-0x280) = 0x1bd80 from rfl, q] at lo
  apply load.then_segment verifier_image (k := 5) (by decide)
  rw [← Verifier.code, zstd_sequence_table.read, hi, lo, p0, q0]
  exact Link.Reaches.load rom.max.1 rom.max.2
    (Link.Reaches.load rom.symbols.1 rom.symbols.2 (Link.Reaches.tail _ _ _ _))

private theorem limitArgs (op : Alu) (w : Registers) :
    let r := limits op (upper w)
    r 11 = w 11 ∧ r 12 = w 12 ∧ r 15 = enter rv w 15 := ⟨rfl,rfl,rfl⟩

private theorem readerKeep (op : Alu) (w : Registers) (log size : Nat) :
    Preserved w (reader op (limits op w) log size) := by
  intro i q
  have away : i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 14 ∧ i ≠ 16 := by
    simp [volatile] at q; omega
  simp only [reader, limits, put, away, ↓reduceIte]

theorem zstdReadFse (hit : Link.AtPC text domain s fuel ZstdPC.table w m)
    (mode : w 14 = 2) (idx : w 13 < 3) (rom : Link.Rodata domain dataAddress rodata m)
    (bound : logAddress w < 2^64) :
    ∃ t, ReaderCall w t ∧ Link.AtPC text domain s (fuel+20) ZstdPC.readFse t m := by
  have before := entered hit mode idx (Constants.release rom idx)
  let r := limits rv (upper w)
  let u := reader rv r (maxLog (w 13)) (alphabet (w 13))
  have step := zstd_sequence_table.tail rv u
  dsimp only at step
  rw [zstd_sequence_reader, dispatch_zero] at step
  have done := before.then_tail verifier_image (by decide) step
  obtain ⟨_, _, ready, _⟩ := hit
  obtain ⟨a, one, _⟩ := ready.gprs ⟨10, by decide⟩
  obtain ⟨b, two, _⟩ := ready.gprs ⟨11, by decide⟩
  change a.toNat = w 11 at one
  change b.toNat = w 12 at two
  have keep := (upper.keep w).trans (readerKeep rv (upper w) (maxLog (w 13)) (alphabet (w 13)))
  obtain ⟨size, max, _⟩ := params (w 13)
  obtain ⟨input, table, log, logMax, symbols⟩ :=
    readerValues rv r (maxLog (w 13)) (alphabet (w 13)) (auipc (address (ZstdPC.table+44)) 0)
  obtain ⟨src, dst, ptr⟩ := limitArgs rv w
  refine ⟨_, ⟨keep.trans (Preserved.put_reg _ _ _ rfl), input.trans ?_, table.trans ?_,
    log.trans ?_, logMax.trans (signedSmall max), symbols.trans (signedSmall size)⟩, done⟩
  · rw [show r 11 = w 11 from src]
    exact Nat.mod_eq_of_lt (one ▸ a.isLt)
  · rw [show r 12 = w 12 from dst]
    exact Nat.mod_eq_of_lt (two ▸ b.isLt)
  rw [show r 15 = enter rv w 15 from ptr, enter.log idx bound]
  exact Nat.mod_eq_of_lt bound

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
