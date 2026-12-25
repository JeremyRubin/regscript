import SourceRegisterCode

/-! Decode the two-byte dirty mask and choose the storage class for
  this register. The source selector is the shift count. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}

private theorem flag (small : index < 15) (bound : dirty < 65536) :
    rv.mask (rv.shift dirty index) 1 = 0 ↔ dirty.testBit index = false := by
  change (srlw dirty index &&& 1) = 0 ↔ _
  have := Nat.shiftRight_le dirty index
  rw [srlw, Nat.mod_eq_of_lt (show dirty < 2^32 by omega),
    Nat.mod_eq_of_lt (show index < 32 by omega), sx, if_pos (by omega), Nat.and_one_is_mod]
  have bit := Nat.testBit_shiftRight (i := index) (j := 0) dirty
  rw [Nat.testBit_zero, Nat.add_zero] at bit
  rw [← bit, decide_eq_false_iff_not]
  omega

theorem RegisterCode.select (code : RegisterCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Selected text domain s v m sel (source+3))
    (abi : Args v pc sel) (small : sel.toNat < 15)
    (mapped : Mapped domain 8 (v 10+352)) (value : readLE m 8 (v 10+352) = pool)
    (live : pool ≠ 0) (room : pool+1876 ≤ 2^64)
    (flags : Mapped domain 2 (pool+1874)) (mask : readLE m 2 (pool+1874) = dirty) :
    ∃ fuel w, Fields v w sel ∧ w 12 = pool ∧
      Link.AtPC text domain s fuel (if dirty.testBit sel.toNat then source+9 else source+31) w m := by
  obtain ⟨fuel, w, fields, entry⟩ := hit
  have := abi.machine
  let t := put w 12 pool
  have next : Link.AtPC text domain s (fuel+2) (source+5) t m := by
    apply entry.then_segment image (by decide)
    rw [code.pool, fields.machine,
      show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load mapped value ?_
    rw [if_neg live]
    exact Link.Reaches.tail _ _ _ _
  have data : Fields v (dirtyRegs rv t dirty) sel :=
    (((fields.put12 _).put14 _).put14 _).put14 _
  have bit : dirtyRegs rv t dirty 14 = 0 ↔ dirty.testBit sel.toNat = false := by
    change rv.mask (rv.shift dirty (w 11)) 1 = 0 ↔ _
    rw [fields.selector]
    exact flag small (mask ▸ read_fits m 2 _)
  refine ⟨fuel+2+4, _, data, rfl, ?_⟩
  apply next.then_segment image (show 0 < 4 by decide)
  rw [code.dirty, show t 12 = pool from rfl,
    show rv.plus pool 1874 = pool+1874 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load flags mask ?_
  dsimp only
  cases test : dirty.testBit sel.toNat with
  | false =>
    rw [if_pos (bit.mpr test)]
    exact Link.Reaches.tail _ _ _ _
  | true =>
    rw [if_neg (fun h => Bool.noConfusion (test.symm.trans (bit.mp h)))]
    exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
