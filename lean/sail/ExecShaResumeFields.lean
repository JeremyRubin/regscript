import ExecShaResumeEnter
import ExecShaResumeDecode

/-! The six blocks of the decoder share two live values, the segment count and the pointer to the saved bytes. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}

structure Reading (domain : Nat → Prop) (v w : Registers) (pc sp : Nat) (m : RAM) : Prop
    extends Frame domain v w pc sp m where
  count : w 9 = v 13
  source : w 18 = v 10

theorem Reading.keep (live : Reading domain v w pc sp m)
    (same : ∀ j, sp+184 ≤ j → j < sp+288 → a j = m j) :
    Reading domain v w pc sp a :=
  ⟨live.toFrame.keep same,live.count,live.source⟩

theorem Reading.set (live : Reading domain v w pc sp m) (i x : Nat)
    (ok : (volatile i = true ∨ i ∈ slots.map Prod.fst) ∧ i ≠ 9 ∧ i ≠ 18) :
    Reading domain v (put w i x) pc sp m :=
  ⟨live.toFrame.put i x ok.1, (if_neg (Ne.symm ok.2.1)).trans live.count,
    (if_neg (Ne.symm ok.2.2)).trans live.source⟩

def stateLowAt (w : Registers) (xs : Bytes) :=
  stateLowRegs w
    (atByte xs 0) (atByte xs 1) (atByte xs 2) (atByte xs 3)
    (atByte xs 4) (atByte xs 5) (atByte xs 6) (atByte xs 7)
    (atByte xs 8) (atByte xs 9) (atByte xs 10) (atByte xs 11)
    (atByte xs 12) (atByte xs 13) (atByte xs 14) (atByte xs 15)

theorem Reading.stateLow (live : Reading domain v w pc sp m) (xs : Bytes) :
    Reading domain v (stateLowAt w xs) pc sp m := by
  unfold stateLowAt stateLowRegs
  iterate 16 refine Reading.set ?_ _ _ (by decide)
  exact live

def stateHighAt (op : Alu) (w : Registers) (xs : Bytes) :=
  stateHighRegs op w
    (atByte xs 33) (atByte xs 34) (atByte xs 35) (atByte xs 16)
    (atByte xs 17) (atByte xs 18) (atByte xs 19) (atByte xs 20)
    (atByte xs 21) (atByte xs 22) (atByte xs 23)

theorem Reading.stateHigh (live : Reading domain v w pc sp m) (op : Alu) (xs : Bytes) :
    Reading domain v (stateHighAt op w xs) pc sp m := by
  unfold stateHighAt stateHighRegs
  iterate 20 refine Reading.set ?_ _ _ (by decide)
  exact live

def countLowAt (op : Alu) (w : Registers) (xs : Bytes) :=
  countLowRegs op w
    (atByte xs 36) (atByte xs 37) (atByte xs 38) (atByte xs 39)

theorem Reading.countLow (live : Reading domain v w pc sp m) (op : Alu) (xs : Bytes) :
    Reading domain v (countLowAt op w xs) pc sp m := by
  unfold countLowAt countLowRegs
  iterate 16 refine Reading.set ?_ _ _ (by decide)
  exact live

def countHighAt (op : Alu) (w : Registers) (xs : Bytes) :=
  countHighRegs op w
    (atByte xs 24) (atByte xs 25) (atByte xs 26) (atByte xs 27)
    (atByte xs 28) (atByte xs 29) (atByte xs 30) (atByte xs 31)

theorem Reading.countHigh (live : Reading domain v w pc sp m) (op : Alu) (xs : Bytes) :
    Reading domain v (countHighAt op w xs) pc sp m := by
  unfold countHighAt countHighRegs
  iterate 20 refine Reading.set ?_ _ _ (by decide)
  exact live

def assembleAt (op : Alu) (w : Registers) (xs : Bytes) :=
  assembleRegs op w
    (atByte xs 2) (atByte xs 32)

theorem Reading.assemble (live : Reading domain v w pc sp m) (op : Alu) (xs : Bytes) :
    Reading domain v (assembleAt op w xs) pc sp m := by
  unfold assembleAt assembleRegs
  iterate 15 refine Reading.set ?_ _ _ (by decide)
  exact live

def joinAt (op : Alu) (w : Registers) (xs : Bytes) :=
  joinRegs op w
    (atByte xs 3) (atByte xs 7)

theorem Reading.join (live : Reading domain v w pc sp m) (op : Alu) (xs : Bytes) :
    Reading domain v (joinAt op w xs) pc sp m := by
  unfold joinAt joinRegs
  iterate 17 refine Reading.set ?_ _ _ (by decide)
  exact live

def assembled (op : Alu) (w : Registers) (xs : Bytes) :=
  let w := stateLowAt w xs
  let w := stateHighAt op w xs
  let w := countLowAt op w xs
  let w := countHighAt op w xs
  let w := assembleAt op w xs
  joinAt op w xs

theorem assembled.fields (op : Alu) (w : Registers) (xs : Bytes) :
    let t := assembled op w xs
    op.low (t 29) = headWord op xs 0 ∧ op.low (t 13) = headWord op xs 4 ∧
    op.low (t 14) = headWord op xs 8 ∧ op.low (t 15) = headWord op xs 12 ∧
    op.low (t 16) = headWord op xs 16 ∧ op.low (t 17) = headWord op xs 20 ∧
    op.low (t 5) = headWord op xs 24 ∧ op.low (t 12) = headWord op xs 28 ∧
    t 11 = hi op xs ∧ t 10 = atByte xs 32 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
