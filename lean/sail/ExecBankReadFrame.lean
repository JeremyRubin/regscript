import ExecBankReadCode

/-! The inline caller pins the machine and destination while deque_read
  uses its volatile registers for slot lookup. -/
namespace RegScript.RV64.SailProof.BankOp.Read

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge SourceOp

variable {text : List Nat} {domain : Nat → Prop} {m a z : RAM} {s : Cpu}
  {v w t u : Registers} {start pc fuel pool id workspace width len p helper writer : Nat}
  {row first fwd capacity count age arena lengths i j : Nat} {d : ReleaseDirectory.Bank}
  {work : Work} {bank : ReleaseMachine.Bank} {xs : Bytes}

structure Live (domain : Nat → Prop) (v w : Registers) (pc start : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 10 = v 10
  reg : w 8 = v 13
  saved : w 18 = v 10
  link : w 1 = address (start+43)
  out : w 13 = base v+16

theorem Live.temp (h : Live domain v w pc start m) (i n : Nat)
    (ok : volatile i = true ∧ i ≠ 1 ∧ i ≠ 10 ∧ i ≠ 13) :
    Live domain v (put w i n) pc start m := by
  refine ⟨h.toFrame.put i n (.inl ok.1), ?_, ?_, ?_, ?_, ?_⟩
  · exact (if_neg (Ne.symm ok.2.2.1)).trans h.machine
  · exact (if_neg (by rintro rfl; have := ok.1; contradiction)).trans h.reg
  · exact (if_neg (by rintro rfl; have := ok.1; contradiction)).trans h.saved
  · exact (if_neg (Ne.symm ok.2.1)).trans h.link
  exact (if_neg (Ne.symm ok.2.2.2)).trans h.out

structure Address (domain : Nat → Prop) (v w : Registers) (pc start : Nat) (m : RAM)
    (row arena lengths fwd : Nat) : Prop extends Live domain v w pc start m where
  bank : w 11 = row
  table : w 16 = lengths
  storage : w 14 = arena
  index : w 15 = fwd

def Found (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start helper : Nat) (m : RAM) (p len : Nat) :=
  ∃ fuel t, Live domain v t pc start m ∧ t 14 = p ∧ t 12 = len ∧
    Link.AtPC text domain s fuel (helper+41) t m

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Read
