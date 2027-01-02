import ExecPolicySizeCode
import ExecPolicyWriteWord
import WalkExecAllWriteCall
import WalkExecAllLiteralMemory
import WalkExecVerifySource
import WalkExecAllUnaryEntry

/-! SIZE calls write_word from the policy frame on an operand read.
  The program length path restores that frame and tail-calls the
  same function. Both expose a borrowed eight-byte source at SP. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge PolicyOp.WriteWord

variable {e : Main} {k : Scope} {pos byte policy word take reader writer n : Nat}
  {l : BatchId.Site} {b : UInt8} {rest : Bytes}
  {s : Cpu} {w t : Registers} {z m : RAM} {work : Work} {calls : UInt32}

theorem sizeWrite
    (unary : Unary.Linked e.text e.bytes e.addr e.start byte policy)
    (put : PolicyOp.Size.AtWord e.text e.domain s t (e.start+595) word m n)
    (saved : WalkCaller e.domain e.v w t e.caller e.pc z e.site e.owner)
    (top : t 2+112 = e.v 2) (machine : t 10 = e.v 10) (dst : t 13 = b.toNat%16)
    (spills : WalkSpills e.v m z)
    (state : ExecutionState e.domain e.v m (e.caller 11) e.program e.dir.routines.length
      e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) e.activation.stack)
    (entry : DequeCaller e.domain e.v e.caller e.pc)
    (space : MoveSpace e.domain e.v (e.caller 11) e.program.length e.bytes.length e.workspace e.width)
    (origin : e.addr = 0x1bca0)
    (control : ControlCode e.text e.bytes e.addr e.site e.start l policy take reader)
    (code : PolicyOp.WriteWord.Code (loadLinked e.text 0) word writer) :
    ∃ a u, ReadStep e.v a m ∧
      ExecutionState e.domain e.v a (e.caller 11) e.program e.dir.routines.length
        e.addr e.bytes work calls (k.reader e.activation e.dir pos rest) e.activation.stack ∧
      WriteCall e s u a writer (word+21) (b.toNat%16) (u 2) (ReleaseWords.word n) ∧
      (e.v 2-writerDepth ≤ u 2 ∧ u 2+56 ≤ e.v 2) ∧ WriteReturn e u a (word+21) := by
  obtain ⟨ret, _, v, hit, fits, link, ptr, dest, value, lo, hi, resume⟩ := put
  have := entry.top
  have := entry.high
  have := entry.machine
  have := space.room
  unfold PolicyOp.base at lo
  have room : 16 ≤ v 2 := by omega
  have frame : PolicyOp.WriteWord.base v+16 = v 2 := Nat.sub_add_cancel room
  have stack : Mapped e.domain 16 (PolicyOp.WriteWord.base v) := by
    intro i lower upper
    by_cases old : e.v 2-4016 ≤ i
    · exact entry.stack i old (by omega)
    exact space.mapped i (by omega) (by omega)
  have entered := code.call control.finish.image hit fits room value
  let u := writerRegs v word
  let a := PolicyOp.WriteWord.saved v m n
  have sp : u 2 = PolicyOp.WriteWord.base v := rfl
  have writes : ReadStep e.v a m :=
    fun i out _ _ => PolicyOp.WriteWord.saved.keep room (by omega)
  have outer : WalkSpills e.v a m :=
    fun i live => PolicyOp.WriteWord.saved.keep room (by omega)
  refine ⟨a, u, writes, ?_, ⟨writerRegs.fits fits entered, rfl,
    ptr.trans machine, dest.trans dst,
    Nat.mod_eq_of_lt (by have := fits 2; omega : PolicyOp.WriteWord.base v+0 < 2^64),
    rfl, PolicyOp.WriteWord.saved.value room (fits 2) stack, _, entered⟩, by omega, ?_⟩
  · apply readArgs (args := []) state entry origin space writes
    · exact state.budget.keep fun i lower upper => PolicyOp.WriteWord.saved.keep room (by omega)
    exact (read_same _ _ fun _ lower upper => PolicyOp.WriteWord.saved.keep room (by omega)).trans
      state.driver.current.position
  intro back r ok result same low
  apply localPolicyStatus (saved.keep spills) control.effect unary
    (fun i live => (same i live).trans (outer i live))
  apply resume (code.resume control.finish.image fits link room stack result
    (fun i lower upper => low i lower (by omega)))
  exact fun i lower upper => (low i (by omega) (by omega)).trans
    (PolicyOp.WriteWord.saved.keep room (.inr lower))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
