import RegScript.Obligations
import RegScript.Hash

namespace RegScript.VM

/-- Read one preimage, hash it to the selected width and enforce equality
with the literal commitment. Width and count are both wire immediates. -/
def hashlock (count width : UInt8) (digest : Bytes) : Bytes :=
  [0, count, 0x10, width, 1, 0, 0xc0, 0xff, width] ++ digest

private def hashlockCode (count width : UInt8) (digest : Bytes) : List Wire.Instr :=
  [.op 0 0 [count], .op 2 0x10 [width,1,0], .op 6 0xc0 ([0xff,width] ++ digest)]

private theorem scan_hashlock (count width : UInt8) (digest : Bytes) (hlen : digest.length = width.toNat) :
    Wire.scan (hashlock count width digest) = .program (hashlockCode count width digest) := by
  have lit : Wire.frame 0xc0 (0xff :: width :: digest) =
      some (.op (0xff :: width :: digest) []) := by
    change Wire.fixed (2 + width.toNat) (0xff :: width :: digest) = _
    have hl : (0xff :: width :: digest).length = 2 + width.toNat := by simp [hlen]; omega
    simp [Wire.fixed, Wire.span, ← hl]
  change Wire.scanRange (digest.length + 7) 6 0 0 (0xc0 :: 0xff :: width :: digest)
    [.op 2 0x10 [width,1,0], .op 0 0 [count]] = _
  rw [Wire.scanRange, lit]
  rfl

theorem hashlock_ne_marker (ctx : Context) (count width : UInt8) (digest stream : Bytes)
    (hlen : digest.length = width.toNat) (budget : Nat) :
    evalLeaf ctx (hashlock count width digest) stream budget ≠ some .marker := by
  rw [evalLeaf, scan_hashlock count width digest hlen]
  cases h : execCode ctx none (hashlockCode count width digest) { stream, work := budget } with
  | none => simp [h]
  | some st => simp [h,finish]

open Proof

/-- Normal success characterizes both the satisfying witness and its exact work cost.
The count is the immediate byte of READ. Its zero encoding fails execution. -/
theorem hashlock_iff (ctx : Context) (count width : UInt8) (digest stream : Bytes)
    (hlen : digest.length = width.toNat) (hwidth : 1 ≤ width.toNat ∧ width.toNat ≤ 32) (budget rem : Nat) :
    evalLeaf ctx (hashlock count width digest) stream budget = some (.normal rem) ↔
      count ≠ 0 ∧ stream.length = count.toNat ∧
      budget = rem + 6 + blocks count.toNat + units width.toNat ∧
      (ctx.sha256 stream).length = 32 ∧ (ctx.sha256 stream).take width.toNat = digest := by
  refine (leafVC_iff ctx (hashlock count width digest) stream budget
    (· = some (.normal rem))).symm.trans ?_
  rw [leafVC, scan_hashlock count width digest hlen]
  simp only [hashlockCode, codeVC, instrVC, reduceCtorEq]
  simp [instrVC, observe_bind, observe_debit, observe_guarded, observe_guard, observe.eq_2,
    base, Machine.read, Machine.write, Machine.source, finish, segments, hashN, hlen, units]
  have hc := count.toNat_lt
  by_cases hs : stream.length = count.toNat
  · have ht : stream.take count.toNat = stream := List.take_of_length_le (by omega)
    simp [hs, ht]
    by_cases hhash : (ctx.sha256 stream).length = 32
    · simp [hhash]
      by_cases hn : count = 0 <;> by_cases he : (ctx.sha256 stream).take width.toNat = digest <;>
        simp [hn, he] <;> omega
    · simp [hhash]
  · omega

/-- Every four-byte SHA-256 commitment has the same spending condition.
The quantification in Implements ranges over all possible witness streams. -/
theorem hashlock32_implements (ctx : Context) (count : UInt8) (digest : Vector UInt8 4)
    (budget : Bytes → Nat) :
    Implements {ctx with sha256 := Hash.sha256} (hashlock count 4 digest.toArray.toList) budget
      (fun stream => count ≠ 0 ∧ stream.length = count.toNat ∧
        7 + blocks count.toNat ≤ budget stream ∧
        (Hash.sha256 stream).take 4 = digest.toArray.toList) := by
  let ctx' := {ctx with sha256 := Hash.sha256}
  let d := digest.toArray.toList
  have hd : d.length = 4 := by simp [d]
  intro stream
  change (evalLeaf ctx' (hashlock count 4 d) stream (budget stream)).isSome ↔ _
  have rule (rem : Nat) := hashlock_iff ctx' count 4 d stream hd (by decide) (budget stream) rem
  simp [ctx', units, Nat.add_assoc] at rule
  constructor
  · intro ok
    cases he : evalLeaf ctx' (hashlock count 4 d) stream (budget stream) with
    | none => simp [he] at ok
    | some result =>
      cases result with
      | marker => exact False.elim (hashlock_ne_marker ctx' count 4 d stream hd _ he)
      | normal rem =>
        obtain ⟨hn,hs,hwork,hh⟩ := (rule rem).mp he
        exact ⟨hn,hs,by omega,hh⟩
  · rintro ⟨hn,hs,hb,hh⟩
    let rem := budget stream - (7 + blocks count.toNat)
    have he := (rule rem).mpr ⟨hn,hs,by dsimp [rem]; omega,hh⟩
    simp [ctx', he]

end RegScript.VM
