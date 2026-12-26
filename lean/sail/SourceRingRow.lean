import SourceRingIndex
import RegScript.ReleaseDirectory

/-! Relate a live descriptor to its six machine fields. Only the
  current first and count can change as elements enter and leave. -/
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

structure Row (domain : Nat → Prop) (m : RAM) (row arena : Nat) (b : ReleaseDirectory.Bank)
    (first count : Nat) : Prop where
  room : row+24 ≤ 2^64
  mapped : Mapped domain 24 row
  offset : readLE m 4 row = b.offset
  capacity : readLE m 4 (row+4) = b.capacity
  start : readLE m 4 (row+8) = first
  countEq : readLE m 4 (row+12) = count
  width : readLE m 4 (row+16) = b.width
  stride : readLE m 4 (row+20) = b.stride
  cursor : first < b.capacity
  live : count ≤ b.capacity
  positive : 0 < b.stride
  limit : b.offset+b.capacity*b.stride ≤ 520000
  space : arena+b.offset+b.capacity*b.stride ≤ 2^64

def slotPtr (arena : Nat) (b : ReleaseDirectory.Bank) (i : Nat) :=
  arena+b.offset + i*b.stride

theorem Row.small (data : Row domain m row arena b first count) : b.capacity ≤ 520000 := by
  have := data.limit
  have := Nat.mul_le_mul_left b.capacity data.positive
  omega

theorem Row.countBound (data : Row domain m row arena b first count) : count ≤ 520000 :=
  Nat.le_trans data.live data.small

theorem Row.base (data : Row domain m row arena b first count) : arena+b.offset < 2^64 := by
  have := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) data.cursor) data.positive
  have := data.space
  omega

theorem Row.slot (data : Row domain m row arena b first count) (live : index < b.capacity) :
    index*b.stride < 2^32 ∧ slotPtr arena b index < 2^64 := by
  have := Nat.mul_lt_mul_of_pos_right live data.positive
  have := data.limit
  have := data.space
  unfold slotPtr
  omega

structure Lookup (loop : Bool) (v w : Registers) (row arena lengths forward : Nat) : Prop where
  saved : Preserved v w
  index : w (if loop then 14 else 11) = forward
  base : w (if loop then 11 else 16) = arena
  dest : w 13 = v 12
  descriptor : w 12 = row
  table : w (if loop then 15 else 14) = lengths

theorem SlotCode.load (code : SlotCode (loadLinked text 0) source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (source+rowStart loop) w m)
    (fields : Lookup loop v w row arena lengths forward)
    (data : Row domain m row arena b first count) :
    Link.AtPC text domain s (fuel+4) (source+rowStart loop+4)
      (metaRegs loop rv w b.offset first b.capacity b.stride) m := by
  have := data.room
  apply hit.then_segment image (by decide)
  rw [code.fields, fields.descriptor,
    show rv.plus row 0 = row from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 8 = row+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 4 = row+4 from Nat.mod_eq_of_lt (by omega),
    show rv.plus row 20 = row+20 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.load (fun k lo hi => data.mapped k lo (by omega)) data.offset
    (Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.start
    (Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.capacity
    (Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.stride
      (Link.Reaches.tail _ _ _ _))))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
