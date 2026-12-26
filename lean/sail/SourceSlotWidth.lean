import SourceSlotReturn

/-! Equal stride and width mean fixed storage. Variable values
  have a two-byte little-endian length followed by the payload. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {width : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
variable {b : ReleaseDirectory.Bank} {row index : Nat} {loop : Bool}

theorem SlotCode.declared (code : SlotCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (source+160) w m)
    (fields : Located loop v w row 0 b.stride index p) (data : Row domain m row arena b first count) :
    if b.stride = b.width then Found text domain s v source p b.width m
    else ∃ t, Preserved v t ∧ t 13 = v 12 ∧ t 11 = p ∧
      Link.AtPC text domain s (fuel+3) (source+163) t m := by
  have := data.room
  have := data.limit
  have := Nat.mul_le_mul_right b.stride (show 1 ≤ b.capacity by have := data.cursor; omega)
  have width : b.width < 1024 := Nat.mod_lt _ (by decide)
  have signed : rv.signed 32 b.width = b.width := if_pos (by omega)
  have stride : rv.addWord b.stride 0 = b.stride := by
    change sx 32 ((b.stride+0)%2^32) = _
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
  let t := put (put w 12 b.width) 14 b.stride
  have saved : Preserved v t :=
    (fields.saved.trans (.put_reg _ 12 _ rfl)).trans (.put_reg _ 14 _ rfl)
  have ready : Link.AtPC text domain s (fuel+3)
      (if b.stride = b.width then source+44 else source+163) t m := by
    apply hit.then_segment image (by decide)
    rw [code.fixed, fields.descriptor, fields.strideEq, stride,
      show rv.plus row 16 = row+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.width ?_
    dsimp only
    rw [signed]
    change Link.Reaches _ (if b.stride = b.width then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i fixed
    rw [if_pos fixed] at ready
    exact ⟨_, _, saved, fields.dest, fields.pointer, fields.strideEq.trans fixed, ready⟩
  rename_i variableWidth
  rw [if_neg variableWidth] at ready
  exact ⟨_, saved, fields.dest, fields.pointer, ready⟩

theorem joinedLength (m : RAM) (p : Nat) :
    rv.join (rv.left (readLE m 1 (p+1)) 8) (readLE m 1 p) = readLE m 2 p := by
  have lo : readLE m 1 p < 256 := read_fits m 1 _
  have hi : readLE m 1 (p+1) < 256 := read_fits m 1 _
  have fits : readLE m 1 (p+1) <<< 8 < 2^64 := by rw [Nat.shiftLeft_eq]; omega
  change ((readLE m 1 (p+1) <<< 8) % 2^64 ||| readLE m 1 p) = _
  rw [Nat.mod_eq_of_lt fits, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) lo,
    Nat.shiftLeft_eq]
  simp only [readLE]
  omega

theorem SlotCode.prefixed (code : SlotCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (source+163) w m)
    (saved : Preserved v w) (dest : w 13 = v 12) (ptr : w 11 = p)
    (room : p+2 < 2^64) (mapped : Mapped domain 2 p) (size : readLE m 2 p = len) :
    Found text domain s v source (p+2) len m := by
  let hi := readLE m 1 (p+1)
  let lo := readLE m 1 p
  let t := put (put w 10 hi) 12 lo
  let u := put (put (put t 10 (rv.left hi 8)) 10 (rv.join (rv.left hi 8) lo)) 11 (rv.plus (w 11) 2)
  have kept : Preserved v u := by
    unfold u t
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact saved
  refine ⟨fuel+6, u, kept, dest, show rv.plus (w 11) 2 = p+2 by rw [ptr]; exact Nat.mod_eq_of_lt (by omega),
    (joinedLength m p).trans size, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.variable_, ptr, show rv.plus p 1 = p+1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun k a b => mapped k (by omega) (by omega)) (rfl : readLE m 1 (p+1) = hi)
    (Link.Reaches.load (fun k a b => mapped k a (by omega)) (rfl : readLE m 1 p = lo)
      (Link.Reaches.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
