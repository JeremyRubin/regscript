import SourceRegisterSelect
import CellWriteResidentAddress

/-! Load the arena base and cell width on a clean register read.
  Use the same payload address calculation as the write path. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}

structure Workspace (domain : Nat → Prop) (m : RAM) (machine workspace width : Nat) : Prop where
  machineField : Mapped domain 8 machine
  pointer : readLE m 8 machine = workspace
  space : workspace+(4080+15*width) ≤ 2^64
  mapped : Mapped domain (4080+15*width) workspace
  size : readLE m 4 (workspace+4056) = width
  positive : 0 < width
  bound : width ≤ 520

structure LengthFields (v w : Registers) (workspace width : Nat) (sel : UInt8) : Prop where
  saved : Preserved v w
  selector : w 11 = sel.toNat
  offset : rv.plus (w 12) 2016 = workspace+2016+2 * sel.toNat
  dest : w 13 = v 12
  base : w 14 = workspace
  size : w 15 = rv.signed 32 width

theorem RegisterCode.cell (code : RegisterCode (loadLinked text 0) source)
    (image : Link.Image text) (entry : Link.AtPC text domain s fuel (source+31) w m)
    (abi : Args v pc sel) (fields : Fields v w sel) (small : sel.toNat < 15)
    (data : Workspace domain m (v 10) workspace width) :
    ∃ t, LengthFields v t workspace width sel ∧
      Link.AtPC text domain s (fuel+2+3) (source+36) t m := by
  have := abi.machine
  have := data.space
  let r := put (put w 14 workspace) 12 (rv.plus workspace 2047)
  have first : Link.AtPC text domain s (fuel+2) (source+33) r m := by
    apply entry.then_segment image (by decide)
    rw [code.workspace, fields.machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load data.machineField data.pointer (Link.Reaches.tail _ _ _ _)
  have header : rv.plus (r 12) 2009 = workspace+4056 := by
    change rv.plus (rv.plus workspace 2047) 2009 = _
    simp only [rv, add]
    omega
  refine ⟨lengthRegs rv r width, ⟨?_, fields.selector, ?_, fields.dest, rfl, rfl⟩, ?_⟩
  · unfold lengthRegs r
    iterate 5 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact fields.saved
  · have formula (op : Alu) : lengthRegs op r width 12 =
        op.plus workspace (op.left (w 11) 1) := rfl
    rw [formula, fields.selector]
    simp only [rv, add, slli, Nat.shiftLeft_eq]
    omega
  apply first.then_segment image (by decide)
  rw [code.lengths, header]
  exact Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.size
    (Link.Reaches.tail _ _ _ _)

theorem LengthFields.addressOf (fields : LengthFields v w workspace width sel)
    (small : sel.toNat < 15) (data : Workspace domain m (v 10) workspace width) :
    dataRegs rv w len 11 = CellWrite.residentPtr workspace width sel.toNat := by
  have formula (op : Alu) : dataRegs op w len 11 =
      op.plus (op.plus (op.plus (w 14) (CellWrite.lowWord op (op.mul (w 15) (w 11)))) 2047) 2033 :=
    rfl
  rw [formula, fields.selector, fields.base, fields.size]
  let t := put (put w 9 sel.toNat) 18 workspace
  exact (CellWrite.residentRegs.addressOf (w := t) small data.bound data.positive data.space
    rfl rfl).2.1

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
