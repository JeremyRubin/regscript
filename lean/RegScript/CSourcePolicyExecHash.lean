import RegScript.CSourceHashValue
import RegScript.CSourcePolicyExecCursor

namespace RegScript.CSource.PolicyExec.Hash
open VM MixedExec Digest

def call (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (op : UInt8) :=
  withOperand e.fetch e s ord fun value next => do
    let (first,last) ← plan op
    let calls := if first == .sha256 then 2 else 1
    let logical := Digest.blocks e.abi (borrowLen value) + calls - 1
    let ripemd := if first == .ripemd160 then logical else if last == .ripemd160 then 1 else 0
    let w ← pay (calls + logical + (ripemd + 3) / 4) next.work
    let out ← compute e.ctx first last (calls == 2) (value.bytes next.cells.memory)
    writeBytes e {next with work := w} dst out

theorem keeps (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (op : UInt8) :
    KeepsSpan s (call e s ord dst op) := by
  apply keepsOperand
  intro v t
  apply keepBind
  rintro ⟨first,last⟩
  exact keepBind _ _ fun _ => keepBind _ _ fun _ => keepsWrite _ _ _ _

theorem call_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (k : Kind)
    (a : UInt8) (tail : Bytes) (frame : ExecFrame) (offset : Nat) {max budget : Nat}
    (good : Valid e s max budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = a :: tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail max budget) (call e s ord dst k.code)
      (policy e.ctx frame offset dst [k.code,a] (view e s)) := by
  have step : policy e.ctx frame offset dst [k.code,a] (view e s) = (do
      let bs ← (view e s).source (ord.map UInt8.toNat) a
      let vm ← (view e s).debit (policyHashWork k.code bs.length)
      vm.write dst (← hashValue e.ctx k.code bs)) := by rw [ordinal]; cases k <;> rfl
  rw [step]
  apply withOperand_eq e.fetch e s ord e.sized good wire
  intro code v bs endCode valid iv ex bound
  have select : plan k.code = some (k.first,k.last) := by cases k <;> rfl
  simp only [select, bind, Option.bind_some, borrowLen_eq iv, ex, Digest.blocks_eq e.abi bs.length (by omega)]
  generalize nEq : ((bs.length + 72) / 64) = n
  have cost :
      let calls := if k.first == .sha256 then 2 else 1
      let logical := n + calls - 1
      let ripemd := if k.first == .ripemd160 then logical else if k.last == .ripemd160 then 1 else 0
      calls + logical + (ripemd + 3) / 4 = policyHashWork k.code bs.length := by
    cases k <;> simp [Kind.first, Kind.last, Kind.code, policyHashWork, nEq] <;> omega
  have twice : (((if k.first == .sha256 then 2 else 1) : Nat) == 2) = (k.first == .sha256) := by
    cases k <;> rfl
  rw [cost, twice, compute_eq]
  apply relBind (pay_eq e {s with code} _ valid small)
  intro w vm h
  rw [← h.2]
  cases hashValue e.ctx k.code bs with
  | none => exact .none
  | some out => simpa only [endCode, Option.bind_some] using writeBytes_eq e {s with code, work := w} dst out h.1

end RegScript.CSource.PolicyExec.Hash
