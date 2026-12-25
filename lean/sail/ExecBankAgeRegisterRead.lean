import ExecBankAgeRegisterSource

/-! The bounded selector and the register length invariant justify
  both fast branches in the indexed resident register read. -/
namespace RegScript.RV64.SailProof.BankOp.Age

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start pc fuel p len id op pool reg workspace width : Nat}
  {tag : UInt8} {xs : Bytes}

private theorem fields (alu : Alu) (w : Registers) (workspace width len : Nat) :
    let t := arena alu w workspace
    let z := payload alu t width
    let u := lengthRegs alu z
    let a := put u 12 len
    t 14 = w 14 ∧ t 12 = alu.plus 0 15 ∧ t 11 = alu.plus workspace 2047 ∧
    u 14 = alu.plus workspace (alu.left (w 14) 1) ∧
    a 16 = alu.signed 32 width ∧
    a 11 = alu.plus (alu.plus (alu.plus workspace
      (CellWrite.lowWord alu (alu.mul (alu.signed 32 width) (w 14)))) 2047) 2033 ∧
    a 12 = len := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem keep (alu : Alu) (workspace width len : Nat)
    (data : Live domain v w pc m id op pool) :
    Live domain v (put (lengthRegs alu (payload alu (arena alu w workspace) width)) 12 len)
      pc m id op pool := by
  unfold lengthRegs payload arena
  iterate 13 refine Live.put ?_ _ _ (by decide)
  exact data

theorem RegisterCode.readValue (code : RegisterCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+436) w m)
    (data : Live domain v w pc m id op pool) (index : w 14 = reg) (small : reg < 15)
    (ws : SourceOp.Workspace domain m (v 10) workspace width)
    (size : readLE m 2 (workspace+2016+2 * reg) = len) (fits : len ≤ width) :
    ∃ t, Live domain v t pc m id op pool ∧
      t 11 = CellWrite.residentPtr workspace width reg ∧ t 12 = len ∧
      Link.AtPC text domain s (fuel+4+8+4) (start+480) t m := by
  have := ws.space
  have := ws.bound
  let r := arena rv w workspace
  let z := payload rv r width
  let u := lengthRegs rv z
  let t := put u 12 len
  obtain ⟨idx,limit,hdr,offset,count,addr,n⟩ := fields rv w workspace width len
  have ok : r 14 < r 12 := by unfold r; rw [idx,index,limit]; exact small
  have header : rv.plus (r 11) 2009 = workspace+4056 := by
    unfold r; rw [hdr]
    simp only [rv,add]; omega
  have field : rv.plus (u 14) 2016 = workspace+2016+2*reg := by
    unfold u z r; rw [offset,index]
    simp only [rv,add,slli,Nat.shiftLeft_eq]; omega
  have first : Link.AtPC text domain s (fuel+4) (start+442) r m := by
    apply hit.then_segment image (by decide)
    rw [code.basePtr, data.machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (data.stack.fits 10)]
    refine Link.Reaches.load ws.machineField ws.pointer ?_
    change Link.Reaches _ (if r 14 < r 12 then _ else _) _ _
    rw [if_pos ok]
    exact Link.Reaches.tail _ _ _ _
  have next : Link.AtPC text domain s (fuel+4+8) (start+465) z m := by
    apply first.then_segment image (by decide)
    rw [code.addressOf,header]
    exact Link.Reaches.load (fun i lo hi => ws.mapped i (by omega) (by omega))
      ws.size (.tail _ _ _ _)
  refine ⟨t,keep rv workspace width len data,addr.trans ?_,n,?_⟩
  · rw [index]
    let regs := put (put w 9 reg) 18 workspace
    exact (CellWrite.residentRegs.addressOf (w := regs) small ws.bound
      ws.positive ws.space rfl rfl).2.1
  apply next.then_segment image (by decide)
  rw [code.length]
  dsimp only
  rw [field]
  refine Link.Reaches.load (fun i lo hi => ws.mapped i (by omega) (by omega)) size ?_
  have valid : t 12 ≤ t 16 := by
    unfold t u z r
    rw [count,n,show rv.signed 32 width = width from if_pos (by omega)]
    exact fits
  change Link.Reaches _ (if t 12 ≤ t 16 then _ else _) _ _
  rw [if_pos valid]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
