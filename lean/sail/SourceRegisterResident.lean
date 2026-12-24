import SourceRegisterWorkspace

/-! Follow read_cell through the length comparison and span stores.
  A value wider than the resident cell reaches the external path. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}

theorem RegisterCode.compareLength (code : RegisterCode (loadLinked text 0) source)
    (image : Link.Image text) (entry : Link.AtPC text domain s fuel (source+36) w m)
    (fields : LengthFields v w workspace width sel) (small : sel.toNat < 15)
    (data : Workspace domain m (v 10) workspace width)
    (size : readLE m 2 (workspace+2016+2 * sel.toNat) = len) :
    Link.AtPC text domain s (fuel+8) (if len ≤ width then source+59 else source+44)
      (dataRegs rv w len) m := by
  have := data.bound
  apply entry.then_segment image (by decide)
  rw [code.data, fields.offset]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) size ?_
  dsimp only
  rw [show dataRegs rv w len 12 = len from rfl, show dataRegs rv w len 15 = w 15 from rfl,
    fields.size, show rv.signed 32 width = width from if_pos (by omega)]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem RegisterCode.resident (code : RegisterCode (loadLinked text 0) source)
    (image : Link.Image text) (entry : Link.AtPC text domain s fuel (source+31) w m)
    (abi : Args v pc sel) (fields : Fields v w sel) (small : sel.toNat < 15)
    (data : Workspace domain m (v 10) workspace width)
    (size : readLE m 2 (workspace+2016+2 * sel.toNat) = len) (fits : len ≤ width) :
    Back text domain s v pc 1 (output v (CellWrite.residentPtr workspace width sel.toNat) len m) := by
  obtain ⟨r, ready, hit⟩ := code.cell image entry abi fields small data
  have next := code.compareLength image hit ready small data size
  rw [if_pos fits] at next
  let t := dataRegs rv r len
  have saved : Preserved v t := by
    unfold t dataRegs
    iterate 7 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact ready.saved
  have := abi.room
  have dest : dataRegs rv r len 13 = v 12 := ready.dest
  refine ⟨fuel+2+3+8+4, put t 10 1, saved.trans (.put_reg _ _ _ rfl), rfl, ?_⟩
  apply next.then_segment image (by decide)
  rw [code.write, abi.target saved, dispatch_zero, dest,
    show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store (ready.addressOf small data) (Link.Reaches.store rfl
    (Link.Reaches.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
