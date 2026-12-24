import ZstdSize
import ZstdRepeatWire
import ZstdMismatch

/-! In a raw section with zero sequences the payload is longer than
  its entire output. Even an otherwise correct CompactSize declaration
  therefore fails the direct prefix check. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

def RunForm.raw (xs : List Byte) : RunForm → List Byte
  | .one => BitVec.ofNat 8 (8*xs.length) :: xs ++ [0]
  | .two => BitVec.ofNat 8 (16*xs.length+4) :: BitVec.ofNat 8 (xs.length/16) :: xs ++ [0]
  | .three => BitVec.ofNat 8 (16*xs.length+12) :: BitVec.ofNat 8 (xs.length/16) ::
      BitVec.ofNat 8 (xs.length/4096) :: xs ++ [0]

theorem RunForm.rawLength (f : RunForm) (xs : List Byte) :
    (f.raw xs).length = f.width+xs.length+1 := by
  cases f <;> simp [raw, width] <;> omega

def rawBody (size : Nat) (f : RunForm) (xs : List Byte) := sizeField size ++ f.raw xs

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc declared : Nat} {f : RunForm} {xs : List Byte}

theorem rawPrefix {base : Nat} (small : declared ≤ 131072) (source : base ≠ 0) :
    prefixResult base (rawBody declared f xs) =
      if f.width+xs.length+1 ≤ declared then declared else 0 := by
  rw [rawBody, (sizeField.shape small).result small source (by rw [RunForm.rawLength]; omega),
    RunForm.rawLength]

theorem zstdRawPrefixReject (entry : Ready s v (ptr 8532)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : DirectEntry domain v)
    (source : Source domain v m (rawBody declared f xs)) (small : declared ≤ 131072)
    (bad : declared ≠ v 14 ∨ declared < f.width+xs.length+1) :
    Link.ThroughFills text domain (fun back => ∃ w r, Arguments v w 8532 ∧
      Preserved v r ∧ r 10 = 0 ∧
      Link.AtPC text domain back 143 pc r (parsed v w m (rawBody declared f xs))) s := by
  apply zstdMismatch entry ram link h source
  have := h.size
  by_cases null : v 11 = 0
  · rw [prefixResult, if_pos null]; omega
  rw [rawPrefix small null]
  split <;> omega

theorem zstdRawExact (entry : Ready s v (ptr 8532)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : DirectEntry domain v)
    (source : Source domain v m (rawBody xs.length f xs)) (size : xs.length = v 14) :
    Link.ThroughFills text domain (fun back => ∃ w r, Arguments v w 8532 ∧
      Preserved v r ∧ r 10 = 0 ∧
      Link.AtPC text domain back 143 pc r (parsed v w m (rawBody xs.length f xs))) s :=
  zstdRawPrefixReject entry ram link h source (size.symm ▸ h.small) (.inr (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
