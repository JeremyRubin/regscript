import ExecSegmentCharge
import RegScript.RV.Verifier.OperandReader

/-! CHAIN reads its selector count directly in the callee. The two
  loops have a common instruction layout after this prefix. -/
namespace RegScript.RV64.SailProof.SegmentOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

open WalkBatch CSource.Charge

def loadedCount (op : Alu) (w : Registers) (len pos : Nat) :=
  let t := put (put w 18 (op.plus (w 12) 0)) 19 (op.plus (w 11) 0)
  put (put t 12 len) 11 pos

def readCount (op : Alu) (w : Registers) (ptr b : Nat) :=
  let t := put (put w 8 (op.plus (w 10) 0)) 10 ptr
  let t := put t 12 (op.plus (w 11) 1)
  put (put t 10 (op.plus ptr (w 11))) 20 b

def countPrice (op : Alu) (w : Registers) (left : Nat) :=
  let fee := op.plus (w 20) 7
  put (put (put w 10 (op.signed 32 left)) 11 fee) 11 (op.right fee 3)

structure CountCode (code : List Insn) (header : Nat) : Prop where
  check : ∀ op w, runSegment code op 5 (header+7) w =
    .read 8 (op.plus (w 11) 8) fun len =>
    .read 8 (op.plus (w 11) 16) fun pos =>
      let t := loadedCount op w len pos
      if pos = len then .tail (address (header+58)) t else .tail (address (header+12)) t
  load : ∀ op w, runSegment code op 6 (header+12) w =
    .read 8 (op.plus (w 19) 0) fun ptr =>
    .write 8 (op.plus (w 19) 16) (op.plus (w 11) 1) <|
    .read 1 (op.plus (op.plus ptr (w 11)) 0) fun b =>
      .tail (address (header+18)) (readCount op w ptr b)
  cap : ∀ op w, runSegment code op 2 (header+18) w =
    let t := put w 10 (op.plus 0 64)
    if t 10 < w 20 then .tail (address (header+58)) t else .tail (address (header+20)) t
  price : ∀ op w, runSegment code op 4 (header+20) w =
    .read 4 (op.plus (w 8) 20) fun left =>
      let t := countPrice op w left
      if t 10 < t 11 then .tail (address (header+58)) t else .tail (address (header+24)) t
  args : ∀ op w, runSegment code op 1 (header+24) w =
    .tail (address (header+25)) (put w 9 (op.plus (w 13) 0))

structure Counted (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) :
    Prop extends Frame .plain domain v w pc m where
  machine : w 8 = v 10
  dest : w 13 = v 13
  parts : w 18 = v 12
  reader : w 19 = v 11
  count : w 20 = v 14

theorem CountCode.enter {work : Work} (code : CountCode (loadLinked text 0) start)
    (charge : ChargeCode (loadLinked text 0) (start+7) .counted)
    (layout : Layout (loadLinked text 0) (start+7) .plain) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+18) w m)
    (frame : Counted domain v w pc m) (data : PolicyOp.VerifyMachine domain v m work)
    (above : v 2 ≤ v 13) (below : v 13+8 ≤ v 10) :
    Started .counted text domain s v pc (start+7) m work := by
  let r := put w 10 (rv.plus 0 64)
  have held : Frame .plain domain v r pc m := frame.toFrame.put 10 _ (by decide)
  have cap := code.cap rv w
  dsimp only at cap
  rw [frame.count, show put w 10 (rv.plus 0 64) 10 = 64 from rfl] at cap
  by_cases large : 64 < v 14
  · rw [if_pos large] at cap
    rw [Started, if_pos (.inl large)]
    exact held.abort layout image (hit.then_tail image (by decide) cap)
  rw [if_neg large] at cap
  have small := Nat.le_of_not_gt large
  have next : Link.AtPC text domain s (fuel+2) (start+20) r m :=
    hit.then_tail image (by decide) cap
  let t := countPrice rv r work.remaining.toNat
  have kept : Frame .plain domain v t pc m := by
    unfold t countPrice
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact held
  have price : t 11 = VM.units (v 14) := by
    change rv.right (rv.plus (w 20) 7) 3 = _
    rw [frame.count, exitPrice small]
  have left : t 10 = rv.signed 32 work.remaining.toNat := rfl
  have step : Link.AtPC text domain s (fuel+2+4)
      (if VM.units (v 14) ≤ work.remaining.toNat then start+24 else start+58) t m := by
    have := data.room
    apply next.then_segment image (by decide)
    rw [code.price, show r 8 = v 10 from frame.machine,
      show rv.plus (v 10) 20 = v 10+20 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun k lo hi => data.mapped k (by omega) (by omega)) data.left ?_
    dsimp only
    simp only [show countPrice rv r work.remaining.toNat 10 = _ from left,
      show countPrice rv r work.remaining.toNat 11 = _ from price,
      ← Nat.not_le, canPay work.remaining small, ite_not]
    split <;> exact .tail _ _ _ _
  by_cases short : work.remaining.toNat < VM.units (v 14)
  · rw [if_neg (Nat.not_le_of_lt short)] at step
    rw [Started, if_pos (.inr short)]
    exact kept.abort layout image step
  have enough := Nat.le_of_not_gt short
  rw [if_pos enough] at step
  have endArgs := step.then_tail image (by decide) (code.args rv t)
  have dest : rv.plus (t 13) 0 = v 13 := by
    rw [show t 13 = v 13 from frame.dest]
    exact Nat.mod_eq_of_lt (frame.stack.fits 13)
  exact charge.funded layout image endArgs (kept.put 9 _ (by decide)) data
    frame.machine dest frame.count frame.parts frame.reader left price enough small above below

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SegmentOp
