import ExecBankDispatch
import ExecBankResident
import ExecBankCellCode
import ExecJoinCharge
import PushRun
import ExecPolicySizeTail

/-! WRITE and PUSH share a resident cell, debit and nested push.
  The operation selects whether a full row can overwrite its oldest slot. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {m a : RAM} {s back : Cpu}
  {v w t u : Registers} {start pc fuel pool id op workspace width reg len p push : Nat}
  {work : Work} {ok : Bool}

def pushBalance (alu : Alu) (w : Registers) (left : Nat) :=
  let t := put (put w 13 left) 12 (alu.plus (w 15) 7)
  put t 12 (alu.right (t 12) 3)

def pushReceipt (alu : Alu) (w : Registers) (spent p : Nat) :=
  let t := put w 14 (alu.signed 32 spent)
  let t := put t 13 (alu.subWord (t 13) (t 12))
  let t := put t 19 (alu.plus (t 19) (2^64-1))
  let t := put t 14 (alu.plus (t 14) (t 12))
  put t 12 p

structure PushCode (code : List Insn) (start push : Nat) : Prop where
  clean : ∀ alu w, runSegment code alu 4 (start+131) w =
    .read 2 (alu.plus (w 8) 1874) fun flags =>
      let t := put w 12 flags
      let t := put t 12 (alu.shift (t 12) (t 13))
      let t := put t 12 (alu.mask (t 12) 1)
      if t 12 = 0 then .tail (address (start+188)) t else .tail (address (start+135)) t
  fee : ∀ alu w, runSegment code alu 4 (start+217) w =
    .read 4 (alu.plus (w 10) 20) fun left =>
      let t := pushBalance alu w left
      if t 13 < t 12 then .tail (address (start+71)) t else .tail (address (start+221)) t
  paid : ∀ alu w, runSegment code alu 7 (start+221) w =
    .read 4 (alu.plus (w 10) 16) fun spent =>
    .read 8 (alu.plus (w 2) 8) fun p =>
      let t := pushReceipt alu w spent p
      .write 4 (alu.plus (t 10) 16) (alu.low (t 14))
        (.write 4 (alu.plus (t 10) 20) (alu.low (t 13))
          (.tail (address (start+228)) t))
  arguments : ∀ alu w, runSegment code alu 3 (start+228) w =
    let t := put w 14 (alu.ltU (w 19) 1)
    let t := put t 10 (alu.plus (w 8) 0)
    .tail (address (start+231)) (put t 13 (alu.plus (w 15) 0))
  call : Replay.callTarget code (start+231) = some (address push)
  resume : ∀ w, runSegment code rv 1 (start+233) w = .tail (address (start+72)) w

structure PushCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc start push : Nat) (m : RAM) (pool id op p len : Nat) : Prop
    extends Frame domain v u pc m where
  args : PushOp.Args u (start+233) pool p len id (decide (op = 1))
  hit : ∃ n, Link.AtPC text domain s n push u m

theorem PushCall.fits (call : PushCall text domain s v u pc start push m pool id op p len) :
    ∀ i, u i < 2^64 := by
  obtain ⟨_, hit⟩ := call.hit
  apply PolicyOp.Size.AtWord.fits hit call.stack.fits
  intro i other
  exact call.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)

theorem PushCall.finish (call : PushCall text domain s v u pc start push m pool id op p len)
    (code : PushCode (loadLinked text 0) start push)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (result : Batch.CallResult text domain back u (start+233) a ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → a i = m i) :
    PolicyOp.Answer text domain back v pc a ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have frame := call.toFrame.keep held (a := a) (fun i lo hi => same i (by rw [call.sp]; omega) hi)
  exact frame.answer layout image (hit.then_tail image (by decide) (code.resume t)) status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
