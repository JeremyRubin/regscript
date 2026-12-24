import Execution.Registers

/-! A concrete RV64IM execution environment. Only the registers used by
these instructions and the extension checks are constrained. -/
namespace RegScript.RV64.SailProof

open LeanRV64D LeanRV64D.Defs LeanRV64D.Functions

noncomputable section

def misaIM : Word := 0x8000000000001100

structure Profile (s : Cpu) : Prop where
  isa : s.regs.get? .misa = some misaIM
  mode : s.regs.get? .cur_privilege = some Privilege.Machine
  security : s.regs.get? .mseccfg = some (0#64 : Word)

structure Ready (s : Cpu) (r : Registers) (pc : Word) : Prop extends Profile s where
  gprs : Gprs s r
  here : s.regs.get? .PC = some pc

structure Staged (s : Cpu) (r : Registers) (pc next : Word) : Prop extends Ready s r pc where
  target : s.regs.get? .nextPC = some next

variable {s : Cpu} {r : Registers} {pc next : Word}

private theorem pc_outside : Outside .PC := by unfold Outside; decide +kernel
private theorem next_outside : Outside .nextPC := by unfold Outside; decide +kernel

theorem ready_exists (pc : Word) (fits : ∀ i, 0 < i → i < 32 → r i < 2^64) :
    ∃ s, Ready s r pc := by
  let s := install default r
  let t := setReg (setReg (setReg s .misa misaIM) .cur_privilege Privilege.Machine)
    .mseccfg (0#64 : Word)
  refine ⟨setReg t .PC pc, ⟨?_, ?_, ?_⟩⟩
  · constructor <;> simp [setReg, t, Std.ExtDHashMap.get?_insert]
  · apply Gprs.set _ pc_outside
    apply Gprs.set _ (by unfold Outside; decide +kernel)
    apply Gprs.set _ (by unfold Outside; decide +kernel)
    exact (installed default fits).set (by unfold Outside; decide +kernel) _
  · simp [setReg]

theorem Ready.stage (h : Ready s r pc) (t : Word) :
    Staged (setReg s .nextPC t) r pc t := by
  refine ⟨⟨?_, h.gprs.set next_outside _, ?_⟩, ?_⟩
  · constructor <;> simp [setReg, Std.ExtDHashMap.get?_insert, h.isa, h.mode, h.security]
  · simp [setReg, Std.ExtDHashMap.get?_insert, h.here]
  · simp [setReg]

theorem Staged.write (h : Staged s r pc next) (d : Index) (w : Word) :
    Staged (write s d w) (put r d.toNat w.toNat) pc next := by
  refine ⟨⟨?_, h.gprs.write d w, ?_⟩, ?_⟩
  · constructor
    · rw [write_preserves s d w (by unfold Outside; decide +kernel : Outside .misa), h.isa]
    · rw [write_preserves s d w (by unfold Outside; decide +kernel : Outside .cur_privilege), h.mode]
    · rw [write_preserves s d w (by unfold Outside; decide +kernel : Outside .mseccfg), h.security]
  · rw [write_preserves s d w pc_outside, h.here]
  · rw [write_preserves s d w next_outside, h.target]

theorem Staged.tick (h : Staged s r pc next) :
    tick_pc () s = .ok () (setReg s .PC next) ∧ Ready (setReg s .PC next) r next := by
  refine ⟨?_, ?_, h.gprs.set pc_outside _, by simp [setReg]⟩
  · have read : readReg .PC (setReg s .PC next) = .ok next (setReg s .PC next) :=
      read_of_get (by simp [setReg])
    have wr : writeReg .PC next s = .ok ⟨⟩ (setReg s .PC next) := rfl
    simp only [tick_pc, Bind.bind, EStateM.bind, read_of_get h.target, wr, read]
    rfl
  · constructor <;> simp [setReg, Std.ExtDHashMap.get?_insert, h.isa, h.mode, h.security]

theorem Profile.enabled (h : Profile s) : currentlyEnabled .Ext_M s = .ok true s := by
  rw [currentlyEnabled]
  simp only [Bind.bind, EStateM.bind, read_of_get h.isa]
  rw [hartSupports]
  rfl

private theorem Profile.zca (h : Profile s) : currentlyEnabled .Ext_Zca s = .ok false s := by
  have c : currentlyEnabled .Ext_C s = .ok false s := by
    rw [currentlyEnabled]
    simp only [Bind.bind, EStateM.bind, read_of_get h.isa, hartSupports]
    rfl
  rw [currentlyEnabled]
  simp only [Bind.bind, EStateM.bind, c]
  simp only [hartSupports]
  rfl

theorem Profile.cfi (h : Profile s) :
    currentlyEnabled .Ext_Zicfilp s = .ok false s := by
  have csr : currentlyEnabled .Ext_Zicsr s = .ok true s := by
    rw [currentlyEnabled, hartSupports]
    rfl
  have lpe : get_xLPE .Machine s = .ok false s := by
    rw [get_xLPE]
    simp only [Bind.bind, EStateM.bind, read_of_get h.security]
    rfl
  rw [currentlyEnabled]
  simp only [Bind.bind, EStateM.bind, csr, read_of_get h.mode, lpe, hartSupports]
  rfl

theorem Profile.elp (h : Profile s) (a : regidx) : update_elp_state a s = .ok () s := by
  simp only [update_elp_state, Bind.bind, EStateM.bind, h.cfi]
  rfl

theorem Profile.jump (h : Profile s) (t : Word) (aligned : t.toNat % 4 = 0) :
    jump_to t s = .ok RETIRE_SUCCESS (setReg s .nextPC t) := by
  have bit0 : Sail.BitVec.access t 0 = 0#1 := by
    change BitVec.ofBool (t[0]) = _
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero, decide_eq_false (by omega)]
    rfl
  have bit1 : Sail.BitVec.access t 1 = 0#1 := by
    change BitVec.ofBool (t[1]) = _
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_succ, Nat.testBit_zero,
      decide_eq_false (by omega)]
    rfl
  unfold jump_to
  rw [bit0, bit1]
  change SailME.run (do
    let _ ← currentlyEnabled .Ext_Zca
    set_next_pc t
    pure RETIRE_SUCCESS) s = _
  simp only [SailME.run, Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run,
    ExceptT.run_bind, ExceptT.run_liftM]
  simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, h.zca]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
