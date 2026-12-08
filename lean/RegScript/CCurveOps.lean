import RegScript.Execute

namespace RegScript.VM.CCrypto

private def limbs (width : UInt8) : UInt32 := (width.toUInt32 + 7) / 8

@[export regscript_curve_load_cost]
def loadCost (width : UInt8) : UInt32 :=
  (1 + 6 * width.toUInt32 + 7) / 8 + 4 * limbs width * limbs width

/-- C uses -1 for an explicit domain. Any tag other than the two named
domain IDs denotes the explicit case in this scalar oracle. -/
@[export regscript_schnorr_cost]
def schnorrCost (tag width : UInt8) : UInt32 :=
  if tag == 0 then 50 else if tag == 1 then 768
  else (10 * width.toUInt32 + 4) * limbs width * limbs width

private theorem limbs_nat (w : UInt8) : (limbs w).toNat = units w.toNat := by
  have bound := w.toNat_lt
  simp [limbs,units]
  omega

theorem loadCost_correct (w : UInt8) :
    (loadCost w).toNat = units (1 + 6 * w.toNat) + 4 * (units w.toNat)^2 := by
  have wl := w.toNat_lt
  have bl : units w.toNat ≤ 32 := by unfold units; omega
  have bnd := Nat.mul_le_mul (show 4 * units w.toNat ≤ 128 by omega) bl
  have a : 6*w.toNat < 2^32 := by omega
  have b : 1+6*w.toNat < 2^32 := by omega
  have c : 1+6*w.toNat+7 < 2^32 := by omega
  have d : 4*units w.toNat < 2^32 := by omega
  have e : 4*units w.toNat*units w.toNat < 2^32 := by omega
  have f : (1+6*w.toNat+7)/8+4*units w.toNat*units w.toNat < 2^32 := by omega
  simp [loadCost, limbs_nat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b,
    Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt d, Nat.mod_eq_of_lt e, Nat.mod_eq_of_lt f]
  simp [units, Nat.pow_two, Nat.mul_assoc]

theorem schnorrCost_explicit (w : UInt8) :
    (schnorrCost 255 w).toNat = (schnorrParams (.explicit w.toNat fields)).2 := by
  have wl := w.toNat_lt
  have bl : units w.toNat ≤ 32 := by unfold units; omega
  have factor : 10*w.toNat+4 ≤ 2554 := by omega
  have p := Nat.mul_le_mul factor bl
  have q := Nat.mul_le_mul p bl
  have a : 10*w.toNat < 2^32 := by omega
  have b : 10*w.toNat + 4 < 2^32 := by omega
  have c : (10*w.toNat + 4)*units w.toNat < 2^32 := by omega
  have d : (10*w.toNat + 4)*units w.toNat*units w.toNat < 2^32 := by omega
  simp [schnorrCost, schnorrParams, limbs_nat, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b,
    Nat.mod_eq_of_lt c, Nat.mod_eq_of_lt d]
  simp [Nat.pow_two, Nat.mul_assoc]

theorem schnorrCost_named (id : Fin 2) :
    (schnorrCost (UInt8.ofNat id.val) w).toNat = (schnorrParams (.named id)).2 := by
  have h : id.val = 0 ∨ id.val = 1 := by omega
  rcases h with h | h <;> simp [schnorrCost, schnorrParams, h]

theorem loadExplicit_correct (ctx : Context) (frame : ExecFrame) (offset : Nat)
    (w : UInt8) (fields : Bytes) (st : Machine) (explicit : w.toNat ≠ 0) :
    policy ctx frame offset 0 (0x23 :: w :: fields) st = (do
      guard (w.toNat ≤ 66 && fields.length == 6 * w.toNat)
      let paid ← st.debit (loadCost w).toNat
      guard (validDomain w.toNat fields)
      pure {paid with curve := .explicit w.toNat fields}) := by
  simp [policy, loadDomain, explicit, loadCost_correct]

theorem zeroLeadingField_rejected (width : Nat) (fields : Bytes) :
    validDomain width (0 :: fields) = false := by
  simp [validDomain]

theorem loadNamed_correct (ctx : Context) (frame : ExecFrame) (offset : Nat)
    (id : Fin 2) (st : Machine) :
    policy ctx frame offset 0 [0x23,0,UInt8.ofNat id.val] st =
      some {st with curve := .named id} := by
  rcases (show id.val = 0 ∨ id.val = 1 by omega) with h | h
  · have hi : id = 0 := Fin.ext h
    subst id
    rfl
  · have hi : id = 1 := Fin.ext h
    subst id
    rfl

theorem schnorr_correct (ctx : Context) (frame : ExecFrame) (offset dst : Nat)
    (a b c : UInt8) (st : Machine) :
    policy ctx frame offset dst [0x24,a,b,c] st = (do
      let pk ← st.source frame.ordinals.head? a
      let sig ← st.source frame.ordinals.head? b
      let msg ← st.source frame.ordinals.head? c
      let (w,cost) := schnorrParams st.curve
      guard (pk.length == w && sig.length == 2*w && msg.length == 32)
      let paid ← st.debit cost
      paid.write dst (boolValue (ctx.schnorr st.curve pk sig msg))) := by
  rfl

end RegScript.VM.CCrypto
