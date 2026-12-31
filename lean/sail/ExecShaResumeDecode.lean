import ExecShaResumeWords

/-! Relate the forty byte loads to the public state decoder. The count and the pending suffix determine acceptance for every saved buffer. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}

abbrev octet (xs : Bytes) (i : Nat) := xs[i]?.getD 0
abbrev atByte (xs : Bytes) (i : Nat) := (octet xs i).toNat

theorem atByte_lt (xs : Bytes) (i : Nat) : atByte xs i < 256 := (octet xs i).toNat_lt

private theorem one (xs : Bytes) {p n : Nat} (room : p < xs.length) :
    (xs.drop p).take (n+1) = octet xs p :: (xs.drop (p+1)).take n := by
  rw [List.drop_eq_getElem_cons room,List.take_cons (by omega),octet,List.getElem?_eq_getElem room]
  rfl

theorem word4 (xs : Bytes) (p : Nat) (room : p+4 ≤ xs.length) :
    readWord rv (atByte xs p) (atByte xs (p+1)) (atByte xs (p+2)) (atByte xs (p+3)) =
      (VM.littleEndian ((xs.drop p).take 4).reverse).toUInt32.toNat := by
  rw [readWord_eq]
  iterate 4 rw [one xs (by omega)]
  rfl

theorem lowBits (xs : Bytes) (room : 40 ≤ xs.length) :
    rv.mask (atByte xs 32) 63 = (unpack xs).count % 64 := by
  rw [show rv.mask (atByte xs 32) 63 = atByte xs 32 % 64 from
      Nat.and_two_pow_sub_one_eq_mod _ 6]
  change _ = VM.littleEndian ((xs.drop 32).take 8) % 64
  rw [one xs (by omega)]
  change atByte xs 32 % 64 =
    (atByte xs 32 + 256 * VM.littleEndian ((xs.drop 33).take 7)) % 64
  omega

def hi (op : Alu) (xs : Bytes) :=
  upper op (atByte xs 33) (atByte xs 34) (atByte xs 35) (atByte xs 36)
    (atByte xs 37) (atByte xs 38) (atByte xs 39)

theorem count8 (xs : Bytes) (room : 40 ≤ xs.length) :
    rv.join (hi rv xs) (atByte xs 32) = (unpack xs).count ∧
    rv.right (hi rv xs) 61 = (unpack xs).count / 2^61 ∧ (unpack xs).count < 2^64 := by
  have count : (xs.drop 32).take 8 = [octet xs 32,octet xs 33,octet xs 34,octet xs 35,octet xs 36,octet xs 37,octet xs 38,octet xs 39] := by
    iterate 8 rw [one xs (by omega)]
    rfl
  simp only [unpack,count]
  exact upper_eq (octet xs 32) (octet xs 33) (octet xs 34) (octet xs 35)
    (octet xs 36) (octet xs 37) (octet xs 38) (octet xs 39)

def headWord (op : Alu) (xs : Bytes) (p : Nat) :=
  readWord op (atByte xs p) (atByte xs (p+1)) (atByte xs (p+2)) (atByte xs (p+3))

theorem words8 (xs : Bytes) (room : 40 ≤ xs.length) :
    headWord rv xs 0 = (unpack xs).words.a.toNat ∧
    headWord rv xs 4 = (unpack xs).words.b.toNat ∧
    headWord rv xs 8 = (unpack xs).words.c.toNat ∧
    headWord rv xs 12 = (unpack xs).words.d.toNat ∧
    headWord rv xs 16 = (unpack xs).words.e.toNat ∧
    headWord rv xs 20 = (unpack xs).words.f.toNat ∧
    headWord rv xs 24 = (unpack xs).words.g.toNat ∧
    headWord rv xs 28 = (unpack xs).words.h.toNat :=
  ⟨word4 xs 0 (by omega),
    word4 xs 4 (by omega),
    word4 xs 8 (by omega),
    word4 xs 12 (by omega),
    word4 xs 16 (by omega),
    word4 xs 20 (by omega),
    word4 xs 24 (by omega),
    word4 xs 28 (by omega)⟩

theorem decode_short (short : xs.length < 40) : Extensions.StreamingSha.decode xs = none := by
  simp [Extensions.StreamingSha.decode,guard,show ¬ 40 ≤ xs.length by omega]

theorem decode_long (room : 40 ≤ xs.length) :
    Extensions.StreamingSha.decode xs = if (unpack xs).count / 2^61 ≠ 0 then none
      else if xs.length ≠ (unpack xs).count % 64 + 40 then none else some (unpack xs) := by
  have len : (unpack xs).pending.length = xs.length-40 := List.length_drop
  by_cases large : (unpack xs).count / 2^61 ≠ 0
  · have bad : ¬ (unpack xs).count < 2^61 := by omega
    simp [Extensions.StreamingSha.decode,valid,guard,large,bad]
  by_cases mismatch : xs.length ≠ (unpack xs).count % 64 + 40
  · have bad : (unpack xs).pending.length ≠ (unpack xs).count % 64 := by omega
    simp [Extensions.StreamingSha.decode,valid,guard,large,mismatch,bad]
  have ok : valid (unpack xs) := ⟨by omega,by omega⟩
  simp [Extensions.StreamingSha.decode,guard,ok,room,show xs.length ≤ 103 by omega,large,mismatch]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
