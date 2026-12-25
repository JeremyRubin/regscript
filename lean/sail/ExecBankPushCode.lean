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
  let t := put (put w 12 left) 11 (alu.plus (w 15) 7)
  put t 11 (alu.right (t 11) 3)

def pushReceipt (alu : Alu) (w : Registers) (spent p : Nat) :=
  let t := put w 13 (alu.signed 32 spent)
  let t := put t 14 (alu.subWord (t 12) (t 11))
  let t := put t 19 (alu.plus (t 19) (2^64-1))
  let t := put t 11 (alu.plus (t 13) (t 11))
  put t 12 p

structure PushCode (code : List Insn) (start push : Nat) : Prop where
  clean : ∀ alu w, runSegment code alu 4 (start+111) w =
    .read 2 (alu.plus (w 8) 1874) fun flags =>
      let t := put w 11 flags
      let t := put t 11 (alu.shift (t 11) (t 13))
      let t := put t 11 (alu.mask (t 11) 1)
      if t 11 = 0 then .tail (address (start+168)) t else .tail (address (start+115)) t
  fee : ∀ alu w, runSegment code alu 4 (start+299) w =
    .read 4 (alu.plus (w 10) 20) fun left =>
      let t := pushBalance alu w left
      if t 12 < t 11 then .tail (address (start+52)) t else .tail (address (start+303)) t
  paid : ∀ alu w, runSegment code alu 7 (start+303) w =
    .read 4 (alu.plus (w 10) 16) fun spent =>
    .read 8 (alu.plus (w 2) 16) fun p =>
      let t := pushReceipt alu w spent p
      .write 4 (alu.plus (t 10) 16) (alu.low (t 11))
        (.write 4 (alu.plus (t 10) 20) (alu.low (t 14))
          (.tail (address (start+310)) t))
  arguments : ∀ alu w, runSegment code alu 4 (start+310) w =
    let t := put w 14 (alu.ltU (w 19) 1)
    let t := put t 10 (alu.plus (w 8) 0)
    let t := put t 11 (alu.plus (w 9) 0)
    .tail (address (start+314)) (put t 13 (alu.plus (w 15) 0))
  call : Replay.callTarget code (start+314) = some (address push)
  resume : ∀ w, runSegment code rv 1 (start+316) w = .tail (address (start+53)) w

structure PushCall (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v u : Registers)
    (pc start push : Nat) (m : RAM) (pool id op p len : Nat) : Prop
    extends Frame domain v u pc m where
  args : PushOp.Args u (start+316) pool p len id (decide (op = 1))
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
    (result : Batch.CallResult text domain back u (start+316) a ok)
    (same : ∀ i, u 2 ≤ i → i < v 2 → a i = m i) :
    PolicyOp.Answer text domain back v pc a ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have frame := call.toFrame.keep held (a := a) (fun i lo hi => same i (by rw [call.sp]; omega) hi)
  exact frame.answer layout image (hit.then_tail image (by decide) (code.resume t)) status

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
