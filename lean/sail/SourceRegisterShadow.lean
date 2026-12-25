import SourceRegisterSelect
import CellWriteShadowData

/-! Read a modified preserved register. The halfword length and
  the payload use the same shadow layout as write_cell. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}

private def loadedShadow (op : Alu) (w : Registers) (shadow len : Nat) :=
  let t := shadowRegs op w shadow
  let u := put (put t 11 len) 10 (op.plus (t 10) (t 12))
  put u 10 (op.plus (u 10) 30)

private theorem shadowTarget (small : sel.toNat < 15) (space : shadow+7830 ≤ 2^64)
    (reg : w 11 = sel.toNat) :
    rv.plus (shadowRegs rv w shadow 11) 0 = shadow+2 * sel.toNat ∧
    loadedShadow rv w shadow len 10 = CellWrite.payload shadow sel.toNat := by
  have slot (op : Alu) : shadowRegs op w shadow 11 = op.plus shadow (op.left (w 11) 1) := rfl
  have addr (op : Alu) : loadedShadow op w shadow len 10 =
      op.plus (op.plus shadow (op.plus (op.left (w 11) 9) (op.left (w 11) 3))) 30 := rfl
  rw [slot, addr, reg]
  simp only [rv, add, slli, Nat.shiftLeft_eq, CellWrite.payload]
  constructor <;> omega

theorem RegisterCode.modified (code : RegisterCode (loadLinked text 0) source)
    (common : Code (loadLinked text 0) source) (image : Link.Image text)
    (entry : Link.AtPC text domain s fuel (source+9) w m) (abi : Args v pc sel)
    (fields : Fields v w sel) (deque : w 12 = pool) (small : sel.toNat < 15)
    (room : pool+1876 ≤ 2^64) (ptr : Mapped domain 8 (pool+1864))
    (addressOf : readLE m 8 (pool+1864) = shadow)
    (space : shadow+7830 ≤ 2^64) (mapped : Mapped domain 7830 shadow)
    (size : readLE m 2 (shadow+2 * sel.toNat) = len) :
    Back text domain s v pc 1 (output v (CellWrite.payload shadow sel.toNat) len m) := by
  obtain ⟨slot, address⟩ := shadowTarget (len := len) small space fields.selector
  let u := loadedShadow rv w shadow len
  have hit : Link.AtPC text domain s (fuel+10) (source+116) u m := by
    apply entry.then_segment image (by decide)
    rw [code.shadow, deque, show rv.plus pool 1864 = pool+1864 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load ptr addressOf ?_
    dsimp only
    rw [slot]
    exact Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) size
      (Link.Reaches.tail _ _ _ _)
  have saved : Preserved v u := by
    unfold u loadedShadow shadowRegs
    iterate 9 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact fields.saved
  exact common.writeSpan image hit abi saved fields.dest address rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
