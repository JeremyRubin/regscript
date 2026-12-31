import ExecPolicySchnorrReturn

/-! The register claim is eight bytes, assembled in little-endian order.
  The comparison accepts exactly the canonical word for the reply. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 600000

def combine (op : Alu) (a b c d e f g h : Nat) :=
  let hi := op.join (op.join (op.left b 8) (op.left a 16)) c
  let mid := op.join (op.left d 24) (op.left e 16)
  let lo := op.join (op.left f 8) g
  op.join (op.left (op.join lo (op.join (op.left hi 32) mid)) 8) h

private theorem merge (x y k : Nat) (small : y < 2^k) (fits : x * 2^k < 2^64) :
    rv.join (rv.left x k) y = x * 2^k + y := by
  change (x <<< k) % 2^64 ||| y = _
  rw [Nat.mod_eq_of_lt (by rwa [Nat.shiftLeft_eq]), ← Nat.shiftLeft_add_eq_or_of_lt small,
    Nat.shiftLeft_eq]

private theorem expand (a b c d e f g h : UInt8) :
    combine rv a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat =
      (((a.toNat * 2^16 + b.toNat * 2^8 + c.toNat) * 2^32 +
        (d.toNat * 2^24 + e.toNat * 2^16)) + (f.toNat * 2^8 + g.toNat)) * 2^8 + h.toNat := by
  have := a.toNat_lt
  have := b.toNat_lt
  have := c.toNat_lt
  have := d.toNat_lt
  have := e.toNat_lt
  have := f.toNat_lt
  have := g.toNat_lt
  have := h.toNat_lt
  have hi : rv.join (rv.join (rv.left b.toNat 8) (rv.left a.toNat 16)) c.toNat =
      a.toNat * 2^16 + b.toNat * 2^8 + c.toNat := by
    change (_ ||| _) ||| _ = _
    rw [Nat.or_comm (rv.left b.toNat 8), Nat.or_assoc]
    exact (merge _ (rv.join (rv.left b.toNat 8) c.toNat) 16
      (by rw [merge _ _ _ (by omega) (by omega)]; omega) (by omega)).trans (by
        rw [merge _ _ _ (by omega) (by omega), Nat.add_assoc])
  have lo := merge f.toNat g.toNat 8 (by omega) (by omega)
  have mid : rv.join (rv.join (rv.left d.toNat 24) (rv.left e.toNat 16))
      (f.toNat * 2^8 + g.toNat) =
      (d.toNat * 2^24 + e.toNat * 2^16) + (f.toNat * 2^8 + g.toNat) := by
    change (_ ||| _) ||| _ = _
    rw [Nat.or_assoc, Nat.add_assoc]
    exact (merge _ (rv.join (rv.left e.toNat 16) (f.toNat * 2^8 + g.toNat)) 24
      (by rw [merge _ _ _ (by omega) (by omega)]; omega) (by omega)).trans (by
        rw [merge _ _ _ (by omega) (by omega)])
  have assoc (x y z : Nat) : rv.join (rv.join x y) z = rv.join x (rv.join y z) :=
    Nat.or_assoc _ _ _
  dsimp only [combine]
  have swap (x y : Nat) : rv.join x y = rv.join y x := Nat.or_comm _ _
  rw [hi, lo, swap (f.toNat * 2^8 + g.toNat), assoc, mid, merge _ _ 32 (by omega) (by omega),
    merge _ _ 8 (by omega) (by omega)]
  omega

theorem word_eq (a b c d e f g h : UInt8) (bit : Bool) :
    combine rv a.toNat b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat = bit.toNat ↔
      [h,g,f,e,d,c,b,a] = ReleaseWords.predicate bit := by
  have digits : ReleaseWords.predicate bit = [bit.toNat.toUInt8,0,0,0,0,0,0,0] := by
    cases bit <;> rfl
  rw [expand, digits]
  simp only [List.cons.injEq, and_true]
  have bound : bit.toNat < 2 := by cases bit <;> decide
  have last : bit.toNat.toUInt8.toNat = bit.toNat := by cases bit <;> rfl
  simp only [← UInt8.toNat_inj, last, show (0 : UInt8).toNat = 0 from rfl]
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
