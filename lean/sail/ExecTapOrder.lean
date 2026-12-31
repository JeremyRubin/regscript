import ExecTapData

/-! The signed result of the linked memcmp is positive exactly when the second span sorts first. Equal spans may be supplied in either order. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}

private theorem positive {x y : Nat} (hx : x < 256) (hy : y < 256) :
    rv.signedKey 0 < rv.signedKey (sub x y) ↔ y < x := by
  have key := signedKey_eq (BitVec.ofNat 64 (sub x y))
  have small : sub x y < 2^64 := Nat.mod_lt _ (by decide)
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at key
  rw [show rv.signedKey 0 = 2^63 from rfl]
  unfold sub at *
  split at key <;> omega

private theorem byteAt (src : SourceOp.Borrow domain m p xs) (hi : i < xs.length) :
    readLE m 1 (p + i) = xs[i].toNat := src.bytes _ _ (List.getElem?_eq_getElem hi)

private theorem ordered (left : SourceOp.Borrow domain m p xs)
    (right : SourceOp.Borrow domain m q ys)
    (hl : i < xs.length) (hr : i < ys.length)
    (same : ∀ j < i, readLE m 1 (p+j) = readLE m 1 (q+j))
    (less : readLE m 1 (p + i) < readLE m 1 (q + i)) : xs < ys := by
  refine List.lt_iff_exists.mpr (.inr ⟨i,hl,hr,?_,?_⟩)
  · intro j bound
    have eq := same j bound
    rw [byteAt left (Nat.lt_trans bound hl),byteAt right (Nat.lt_trans bound hr)] at eq
    exact UInt8.toNat_inj.mp eq
  rw [byteAt left hl,byteAt right hr] at less
  exact UInt8.lt_iff_toNat_lt.mpr less

theorem sorted (left : SourceOp.Borrow domain m (w 10) xs)
    (right : SourceOp.Borrow domain m (w 11) ys)
    (hl : w 12 = xs.length) (hr : w 12 = ys.length)
    (result : Link.CompareResult m w t) :
    (rv.signedKey 0 < rv.signedKey (t 10) → order xs ys = [ys,xs]) ∧
    (¬rv.signedKey 0 < rv.signedKey (t 10) → order xs ys = [xs,ys]) := by
  rcases result.detail with ⟨_,same⟩ | ⟨i,bound,same,diff,value,_⟩
  · have eq : xs = ys := by
      refine List.ext_getElem (by omega) ?_
      intro j h₁ h₂
      have raw := same j (by omega)
      rw [byteAt left h₁,byteAt right h₂] at raw
      exact UInt8.toNat_inj.mp raw
    rw [eq]
    unfold order
    split <;> exact ⟨fun _ => rfl,fun _ => rfl⟩
  rw [value,positive (read_fits _ 1 _) (read_fits _ 1 _)]
  constructor
  · intro h
    have lt := ordered right left (i := i) (by omega) (by omega)
      (fun j hj => (same j hj).symm) h
    exact if_neg (fun r => List.lt_asymm lt r)
  intro h
  exact if_pos (ordered left right (i := i) (by omega) (by omega) same (by omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
