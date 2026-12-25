import ExecBankDispatch

/-! READ and replacement share the same age slot. Operand parsing
  can use the reader register as scratch once the address is complete. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Aged (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (id op pool value : Nat) : Prop extends Frame domain v w pc m where
  machine : w 10 = v 10
  dst : w 13 = v 13
  bank : w 9 = id
  index : w 19 = op
  deques : w 8 = pool
  age : readLE m 8 (base v+8) = value

def AgeBranch (code : List Insn) (start : Nat) :=
  ∀ w, runSegment code rv 1 (start+328) w =
    if w 19 = 0 then .tail (address (start+36)) w else .tail (address (start+329)) w

theorem Aged.branch {domain : Nat → Prop} {v w : Registers} {pc id op pool value fuel start : Nat}
    {text : List Nat} {s : Cpu} {m : RAM}
    (data : Aged domain v w pc m id op pool value)
    (code : AgeBranch (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+328) w m) :
    Link.AtPC text domain s (fuel+1) (if op = 0 then start+36 else start+329) w m := by
  apply hit.then_tail image (by decide)
  rw [code, data.index]
  split <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
