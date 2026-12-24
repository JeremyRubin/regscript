import SourceRingSlot
import SourceBorrow

/-! Write the selected bank span to the caller's output pair.
  Default banks read a halfword indexed by the physical slot. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {width : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
variable {b : ReleaseDirectory.Bank} {row index : Nat}

def Found (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (source p len : Nat) (m : RAM) :=
  ∃ fuel w, Preserved v w ∧ w 13 = v 12 ∧ w 11 = p ∧ w 10 = len ∧
    Link.AtPC text domain s fuel (source+151) w m

theorem Found.returned (found : Found text domain s v source p len m)
    (code : SlotCode (loadLinked text 0) source) (image : Link.Image text)
    (abi : Args v pc sel) :
    Back text domain s v pc 1 (output v p len m) := by
  obtain ⟨fuel, w, saved, dest, ptr, len, hit⟩ := found
  have := abi.room
  refine ⟨fuel+4, put w 10 1, saved.trans (.put_reg _ _ _ rfl), rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.write, abi.target saved, dispatch_zero, dest,
    show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store ptr (Link.Reaches.store len (Link.Reaches.tail _ _ _ _))

theorem Found.finish (found : Found text domain s v source p bs.length m)
    (code : SlotCode (loadLinked text 0) source) (image : Link.Image text)
    (abi : Args v pc sel) (input : Borrow domain m p bs)
    (safe : p+bs.length ≤ v 12 ∨ v 12+16 ≤ p)
    (clear : MeterClear (v 10) p bs.length) :
    Reads text domain s v pc m (some bs) :=
  ⟨p, found.returned code image abi, input.stored safe, clear⟩

theorem SlotCode.defaultLength (code : SlotCode (loadLinked text 0) source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (source+108) w m)
    (fields : Located v w row lengths stride index p) (small : index < 520000)
    (room : lengths + 2 * index+2 ≤ 2^64) (mapped : Mapped domain 2 (lengths + 2 * index))
    (size : readLE m 2 (lengths + 2 * index) = len) :
    Found text domain s v source p len m := by
  let t := put (defaultRegs rv w) 10 len
  have saved : Preserved v t := by
    unfold t defaultRegs
    iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact fields.saved
  have address : rv.plus (defaultRegs rv w 12) 0 = lengths + 2 * index := by
    have formula (op : Alu) : defaultRegs op w 12 =
        op.plus (w 15) (op.right (op.left (w 12) 32) 31) := rfl
    rw [formula, fields.table, fields.physical]
    simp only [rv, slli, add, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨fuel+5, t, saved, fields.dest, fields.pointer, rfl, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.table]
  dsimp only
  rw [address]
  exact Link.Reaches.load mapped size (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
