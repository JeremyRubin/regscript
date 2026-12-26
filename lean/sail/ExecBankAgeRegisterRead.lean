import ExecBankAgeRegisterSource

/-! The register length bound selects the resident path. -/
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
    let u := lengthRegs alu t width
    let a := payload alu u len
    t 12 = alu.plus workspace 2047 ∧
    u 12 = alu.plus workspace (alu.left (w 14) 1) ∧
    a 16 = alu.signed 32 width ∧
    a 14 = alu.plus (alu.plus (alu.plus workspace
      (CellWrite.lowWord alu (alu.mul (alu.signed 32 width) (w 14)))) 2047) 1033 ∧
    a 12 = len := ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem keep (alu : Alu) (workspace width len : Nat)
    (data : Live domain v w pc m id op pool) :
    Live domain v (payload alu (lengthRegs alu (arena alu w workspace) width) len)
      pc m id op pool := by
  unfold payload lengthRegs arena
  iterate 12 refine Live.put ?_ _ _ (by decide)
  exact data

theorem RegisterCode.readValue (code : RegisterCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+440) w m)
    (data : Live domain v w pc m id op pool) (index : w 14 = reg) (small : reg < 15)
    (ws : SourceOp.Workspace domain m (v 10) workspace width)
    (size : readLE m 2 (workspace+1036+2 * reg) = len) (fits : len ≤ width) :
    ∃ t, Live domain v t pc m id op pool ∧
      t 14 = CellWrite.residentPtr workspace width reg ∧ t 12 = len ∧
      Link.AtPC text domain s (fuel+13) (start+475) t m := by
  have := ws.space
  have := ws.bound
  let r := arena rv w workspace
  let u := lengthRegs rv r width
  let t := payload rv u len
  obtain ⟨hdr,offset,count,addr,n⟩ := fields rv w workspace width len
  have header : rv.plus (r 12) 1029 = workspace+3076 := by
    unfold r; rw [hdr]
    simp only [rv,add]; omega
  have field : rv.plus (u 12) 1036 = workspace+1036+2*reg := by
    unfold u r; rw [offset,index]
    simp only [rv,add,slli,Nat.shiftLeft_eq]; omega
  rw [index] at addr
  refine ⟨t,keep rv workspace width len data,addr.trans (ws.addressOf small),n,?_⟩
  apply hit.then_segment image (by decide)
  rw [code.read, data.machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (data.stack.fits 10)]
  refine Link.Reaches.load ws.machineField ws.pointer ?_
  change Link.Reaches _ (.read 4 (rv.plus (r 12) 1029) _) _ _
  rw [header]
  refine Link.Reaches.load (fun i lo hi => ws.mapped i (by omega) (by omega)) ws.size ?_
  change Link.Reaches _ (.read 2 (rv.plus (u 12) 1036) _) _ _
  rw [field]
  refine Link.Reaches.load (fun i lo hi => ws.mapped i (by omega) (by omega)) size ?_
  change Link.Reaches _ (if t 12 ≤ t 16 then _ else _) _ _
  change t 12 = len at n
  change t 16 = _ at count
  rw [count,n,show rv.signed 32 width = width from if_pos (by omega),if_pos fits]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Age
