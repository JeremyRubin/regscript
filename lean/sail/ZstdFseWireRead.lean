import ZstdFseWireCursor

/-! A forward bit read consumes the low part of the reservoir, with
    any additional bytes loaded in increasing address order. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Zstd

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem wireSplit (input : ByteArray) (pos width rest : Nat) :
    let x := bitRead input pos (width + rest)
    x % 2^width = bitRead input pos width ∧ x / 2^width = bitRead input (pos+width) rest := by
  dsimp only
  rw [bitRead_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitRead_bound ..),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (bitRead_bound ..),
    Nat.zero_add]
  exact ⟨rfl,rfl⟩

variable {input : ByteArray} {base pos n width : Nat} {w t : Registers} {m : RAM}

private theorem bytesLE (p offset n : Nat)
    (bytes : ∀ i, i < n → (m (p + i)).toNat = byteAt input (offset + i)) :
    readLE m n p = little input offset n := by
  induction n generalizing p offset with
  | zero => rfl
  | succ n ih =>
    rw [readLE,little,show (m p).toNat = byteAt input offset from bytes 0 (by omega)]
    rw [ih (p+1) (offset+1)]
    intro i hi
    rw [Nat.add_assoc, Nat.add_assoc]
    exact bytes (1 + i) (by omega)

theorem BitCursor.read (h : BitCursor input base pos w m)
    (size : n ≤ w 9) (enough : width ≤ w 30 + 8*n) :
    let word := readLE m n (w 21) * 2^w 30 + w 18
    pos + width ≤ 8 * input.size ∧ word % 2^width = bitRead input pos width ∧
      word / 2^width = bitRead input (pos+width) (w 30 + 8*n - width) := by
  have room := h.left
  have offset := h.position
  refine ⟨by omega,?_⟩
  have equal : readLE m n (w 21) = little input (input.size-w 9) n :=
    bytesLE _ _ _ (fun i hi => h.bytes i (by omega))
  have word : readLE m n (w 21) * 2^w 30 + w 18 =
      bitRead input pos (width + (w 30 + 8*n - width)) := by
    rw [Nat.add_sub_of_le enough, bitRead_add, offset, equal, little_eq, h.bits,
      Nat.mul_comm, Nat.add_comm]
  rw [word]
  exact wireSplit input pos width _

theorem BitCursor.advance (h : BitCursor input base pos w m)
    (size : n ≤ w 9) (next : t 21 = w 21+n) (left : t 9 = w 9-n)
    (available : t 30 + width = w 30 + 8*n) (small : t 30 < 8)
    (bits : t 18 = bitRead input (pos+width) (t 30)) :
    BitCursor input base (pos+width) t m := by
  have := h.left
  have := h.next
  have := h.position
  refine ⟨h.fits,by omega,by omega,by omega,small,bits,?_⟩
  intro i hi
  rw [next,Nat.add_assoc,h.bytes _ (by omega),show input.size - w 9 + (n + i) =
    input.size - t 9 + i by omega]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
