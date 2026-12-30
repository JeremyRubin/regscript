import WalkExecStringCode
import WalkExecConstants
import SourceBorrow

/-! Read each special value from the linked read-only image. The fixed
  table spans seven entries between the jump and effect tables. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w t u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {addr start writer site fuel pc owner : Nat}
  {work : Work} {calls : UInt32} {b id : UInt8}

def specialBytes (bytes : List Nat) (id : UInt8) :=
  (List.range 32).map fun i => Link.dataBytes bytes (0x124 + 32 * id.toNat + i)

theorem specialBytes.length : (specialBytes bytes id).length = 32 := by
  simp [specialBytes]

theorem ExecConstants.string (rom : ExecConstants domain v m addr bytes)
    (origin : addr = 0x19a00) (valid : id.toNat ≤ ReleaseConstantFields.lastID) :
    SourceOp.Borrow domain m (specialPtr id) (specialBytes bytes id) := by
  subst addr
  have := rom.coverage.2
  unfold ReleaseConstantFields.lastID at valid
  unfold specialPtr
  refine ⟨by rw [specialBytes.length]; omega, ?_, ?_⟩
  · rw [specialBytes.length]
    exact fun i lo hi => rom.mapped i (by omega) (by omega)
  intro i x get
  have bound := (List.getElem?_eq_some_iff.mp get).choose
  rw [specialBytes.length] at bound
  rw [specialBytes, List.getElem?_map, List.getElem?_eq_getElem
    (by rw [List.length_range]; exact bound), List.getElem_range] at get
  cases get
  rw [readLE, readLE, Nat.mul_zero, Nat.add_zero, show 0x19b24 + 32 * id.toNat + i =
    0x19a00 + (0x124 + 32 * id.toNat + i) by omega, rom.bytes _ (by omega)]

theorem stringRegs.fields (dst : t 8 = lo b) (machine : t 18 = v 10)
    (room : v 10 < 2^64) (index : t 12 = id.toNat) :
    let u := stringRegs t work start
    u 1 = address (start+350) ∧ u 10 = v 10 ∧ u 11 = b.toNat%16 ∧
      u 12 = specialPtr id ∧ u 13 = 32 := by
  refine ⟨rfl, ?_, ?_, ?_, rfl⟩
  · change rv.plus (rv.plus (t 18) 0) 0 = _
    rw [machine,show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt room]
    exact Nat.mod_eq_of_lt room
  · change rv.plus (t 8) 0 = _
    rw [dst, show lo b = b.toNat % 16 from Nat.and_two_pow_sub_one_eq_mod _ 4]
    exact Nat.mod_eq_of_lt (by omega)
  change rv.plus (rv.plus 0x1a000 (2^64-1244)) (rv.left (t 12) 5) = _
  rw [index]
  have := id.toNat_lt
  simp only [rv, add, slli, Nat.shiftLeft_eq, specialPtr]
  omega

theorem stringRegs.frame (frame : Frame domain w pc t m) :
    Frame domain w pc (stringRegs t work start) m := by
  unfold stringRegs stringArgs stringTest
  iterate 14 refine Frame.write ?_ _ _ (by decide)
  exact frame

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight
