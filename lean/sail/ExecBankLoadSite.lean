import ExecBankCellCode

/-! The two inline arms and read_cell load the same descriptor fields
  in the same order with different register allocations. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM} {v w : Registers}
  {start fuel workspace width reg len : Nat}

namespace LoadSite

private theorem outputs (site : LoadSite) (op : Alu) (w : Registers) (workspace width len : Nat) :
    let t := site.header op w workspace
    let u := site.index op t width
    let a := site.payload op u len
    t site.hdr = op.plus workspace 2047 ∧
    u site.hdr = op.plus workspace (op.right (op.left (w site.idx) 32) 31) ∧
    a site.widthReg = op.signed 32 width ∧
    a site.pointer = op.plus (op.plus (op.plus workspace
      (CellWrite.lowWord op (op.mul (op.signed 32 width) (w site.idx)))) 2047) 1033 ∧
    a site.size = len ∧ Preserved w a ∧ a 10 = w 10 ∧ a 13 = w 13 ∧
    (site = .push → a 11 = w 11) := by
  cases site <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, by intro h; first | rfl | contradiction⟩ <;>
    unfold payload index header <;>
    (iterate 12 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)) <;>
    exact .put_reg _ _ _ rfl

theorem clean (site : LoadSite) {inside external : Nat}
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m)
    (code : runSegment (loadLinked text 0) rv 14 start w = site.read rv w inside external)
    (machine : w 10 = v 10) (room : v 10 < 2^64)
    (dst : w site.idx = reg) (small : reg < 15)
    (data : SourceOp.Workspace domain m (v 10) workspace width)
    (field : readLE m 2 (workspace+1036+2*reg) = len) (fits : len ≤ width) :
    ∃ t, Preserved w t ∧ t 10 = v 10 ∧ t 13 = w 13 ∧ (site = .push → t 11 = w 11) ∧
      t site.pointer = CellWrite.residentPtr workspace width reg ∧ t site.size = len ∧
      Link.AtPC text domain s (fuel+14) inside t m := by
  have := data.space
  have := data.bound
  let t := site.header rv w workspace
  let u := site.index rv t width
  let a := site.payload rv u len
  obtain ⟨hdr, offset, count, ptr, size, kept, mach, arg, bank⟩ := site.outputs rv w workspace width len
  change t site.hdr = _ at hdr
  change u site.hdr = _ at offset
  change a site.widthReg = _ at count
  change a site.size = _ at size
  rw [dst] at ptr offset
  have addr : rv.plus (t site.hdr) 1029 = workspace+3076 := by
    rw [hdr]; simp only [rv, add]; omega
  have slot : rv.plus (u site.hdr) 1036 = workspace+1036+2*reg := by
    rw [offset]
    simp only [rv, add, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  refine ⟨a, kept, mach.trans machine, arg, bank, ptr.trans (data.addressOf small), size, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code, read, machine, show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt room]
  refine Link.Reaches.load data.machineField data.pointer ?_
  change Link.Reaches _ (.read 4 (rv.plus (t site.hdr) 1029) _) _ _
  rw [addr]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.size ?_
  change Link.Reaches _ (.read 2 (rv.plus (u site.hdr) 1036) _) _ _
  rw [slot]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) field ?_
  change Link.Reaches _ (if a site.widthReg ≥ a site.size then _ else _) _ _
  rw [count, size, show rv.signed 32 width = width from if_pos (by omega), if_pos fits]
  exact Link.Reaches.tail _ _ _ _

end LoadSite

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
