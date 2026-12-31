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

def RunForm.raw (f : RunForm) (xs : List Byte) :=
  f.header 0 xs.length ++ (xs ++ [0])

theorem RunForm.rawLength (f : RunForm) (xs : List Byte) :
    (f.raw xs).length = f.width+xs.length+1 := by
  simp [raw, headerLength, Nat.add_assoc]

def rawBody (size : Nat) (f : RunForm) (xs : List Byte) := sizeField size ++ f.raw xs

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc declared : Nat} {f : RunForm} {xs : List Byte}

namespace Block

structure RawAt (u : Registers) (a : RAM) (f : RunForm) (xs : List Byte) : Prop where
  mode : kind (byte u a) = 0
  header : width u a = f.width
  count : literalCount u a = xs.length
  bytes : ∀ i x, xs[i]? = some x → (a (u 11+width u a + i)).toNat = x.toNat
  last : sequenceByte u a = 0

theorem rawAt {u : Registers} {a : RAM} (fits : xs.length < f.capacity)
    (backed : ∀ i x, (f.raw xs)[i]? = some x → (a (u 11 + i)).toNat = x.toNat) :
    RawAt u a f xs := by
  obtain ⟨mode, header, count⟩ := headerAt (tag := 0) (tail := xs ++ [0]) (by decide) fits backed
  have payload (i : Nat) (x : Byte) (mem : (xs ++ [0])[i]? = some x) :
      (a (u 11+f.width + i)).toNat = x.toNat := by
    rw [Nat.add_assoc]
    apply backed
    rw [RunForm.raw, List.getElem?_append_right (by rw [RunForm.headerLength]; omega),
      RunForm.headerLength, Nat.add_sub_cancel_left]
    exact mem
  refine ⟨mode, header, count, ?_, ?_⟩
  · intro i x mem
    rw [header]
    apply payload
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp mem
    rw [List.getElem?_append_left hi]
    exact mem
  rw [sequenceByte, used, cost, mode, if_pos rfl, header, count, ← Nat.add_assoc, readLE,
    payload xs.length 0 (by rw [List.getElem?_append_right (by omega), Nat.sub_self]; rfl)]
  rfl

end Block

theorem rawPrefix {base : Nat} (small : declared ≤ 131072) (source : base ≠ 0) :
    prefixResult base (rawBody declared f xs) =
      if f.width+xs.length+1 ≤ declared then declared else 0 := by
  rw [rawBody, (sizeField.shape small).result small source (by rw [RunForm.rawLength]; omega),
    RunForm.rawLength]

theorem zstdRawPrefixReject (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : DirectEntry domain v)
    (source : Source domain v m (rawBody declared f xs)) (small : declared ≤ 131072)
    (bad : declared ≠ v 14 ∨ declared < f.width+xs.length+1) :
    Link.ThroughFills text domain (fun back => ∃ w r, Arguments v w ZstdPC.raw ∧
      Preserved v r ∧ r 10 = 0 ∧
      Link.AtPC text domain back 143 pc r (parsed v w m (rawBody declared f xs))) s := by
  apply zstdMismatch entry ram link h source
  have := h.size
  by_cases null : v 11 = 0
  · rw [prefixResult, if_pos null]; omega
  rw [rawPrefix small null]
  split <;> omega

theorem zstdRawExact (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc) (h : DirectEntry domain v)
    (source : Source domain v m (rawBody xs.length f xs)) (size : xs.length = v 14) :
    Link.ThroughFills text domain (fun back => ∃ w r, Arguments v w ZstdPC.raw ∧
      Preserved v r ∧ r 10 = 0 ∧
      Link.AtPC text domain back 143 pc r (parsed v w m (rawBody xs.length f xs))) s :=
  zstdRawPrefixReject entry ram link h source (size.symm ▸ h.small) (.inr (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
