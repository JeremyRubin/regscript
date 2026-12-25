import ExecVerifyEqualActive
import ExecBaseByteCode
import ExecPolicyVerifyCharge
import SourceBorrow
import RegScript.ReleaseEqualFields

/-! The right operand of VERIFY_EQUAL is a source or a literal.
  In packed mode the signed tag selects the path. Tag 255 reads
  an extra length byte before the shared span read. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace EqualRead

def counted (op : Alu) (w : Registers) :=
  put (put w 11 (op.mask (w 10) 127)) 12 (op.plus 0 (2^64-1))

def args (op : Alu) (w : Registers) (rd : Nat) :=
  put (put w 12 (op.plus (w 2) 16)) 10 (op.plus (w rd) 0)

end EqualRead

open EqualRead in
structure EqualRead (code : List Insn) (start byte take source : Nat) : Prop where
  left : ∀ w, runSegment code rv 1 (start+259) w =
    if w 10 = 0 then .tail (address (start+826)) w else .tail (address (start+260)) w
  pool : ∀ op w, runSegment code op 1 (start+260) w =
    .read 8 (op.plus (w 8) 352) fun q => .tail (address (start+261)) (put w 9 q)
  tag : ByteCall code (start+261) 1583 byte
  mode : ∀ w, runSegment code rv 1 (start+265) w =
    if w 9 = 0 then .tail (address (start+456)) w else .tail (address (start+266)) w
  present : ∀ w, runSegment code rv 1 (start+266) w =
    if w 10 = 0 then .tail (address (start+826)) w else .tail (address (start+267)) w
  kind : ∀ op w, runSegment code op 2 (start+267) w =
    .read 1 (op.plus (w 2) 1583) fun val =>
      let t := put w 10 (op.signed 8 val)
      if op.signedKey (t 10) < op.signedKey 0 then .tail (address (start+518)) t
      else .tail (address (start+269)) t
  selector : ∀ op w, runSegment code op 2 (start+269) w =
    .tail (address (start+460)) (put w 11 (op.mask (w 10) 255))
  invoke : ∀ op w, runSegment code op 2 (start+460) w =
    .tail (address (start+462)) (args op w 8)
  select : Replay.callTarget code (start+462) = some (address source)
  room : address (start+464) < 2^64
  right : ∀ w, runSegment code rv 1 (start+464) w =
    if w 10 = 0 then .tail (address (start+826)) w else .tail (address (start+465)) w
  width : ∀ op w, runSegment code op 4 (start+518) w =
    let t := counted op w
    .write 1 (op.plus (w 2) 1568) (op.byte (t 11))
      (if w 10 ≠ t 12 then .tail (address (start+530)) t else .tail (address (start+522)) t)
  length : ByteCall code (start+522) 1568 byte
  long : ∀ w, runSegment code rv 1 (start+526) w =
    if w 10 = 0 then .tail (address (start+825)) w else .tail (address (start+527)) w
  minimum : ∀ op w, runSegment code op 3 (start+527) w =
    .read 1 (op.plus (w 2) 1568) fun val =>
      let t := put (put w 11 val) 10 (op.plus 0 126)
      if t 10 ≥ val then .tail (address (start+825)) t else .tail (address (start+530)) t
  span : ∀ op w, runSegment code op 2 (start+530) w =
    .tail (address (start+532)) (args op w 18)
  borrow : Replay.callTarget code (start+532) = some (address take)
  valid : ∀ w, runSegment code rv 1 (start+534) w =
    if w 10 = 0 then .tail (address (start+826)) w else .tail (address (start+535)) w
  signed : ∀ op w, runSegment code op 2 (start+535) w =
    .read 1 (op.plus (w 2) 1583) fun val =>
      let t := put w 10 (op.signed 8 val)
      if op.signedKey (t 10) ≥ op.signedKey 0 then .tail (address (start+269)) t
      else .tail (address (start+537)) t
  jump : ∀ w, runSegment code rv 1 (start+537) w = .tail (address (start+465)) w

open Verifier ReleaseEqualFields

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a z : RAM}
  {text : List Nat} {pc start fuel byte take source p len : Nat} {bs xs rest : List UInt8}
  {tag n : UInt8}

def EqualScratch (v : Registers) (a m : RAM) :=
  ∀ i, (i < base v+16 ∨ base v+32 ≤ i) → (i < base v+1568 ∨ base v+1584 ≤ i) →
    (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

theorem EqualScratch.trans (after : EqualScratch v z a) (before : EqualScratch v a m) :
    EqualScratch v z m :=
  fun i span tmp rd => (after i span tmp rd).trans (before i span tmp rd)

theorem EqualActive.retain (live : EqualActive domain v w pc m) (regs : Preserved w u)
    (above : v 2 ≤ v 11) (same : EqualScratch v a m) :
    EqualActive domain v u pc a :=
  ⟨live.toFrame.keep regs (fun i lo hi => same i (by omega) (by omega) (by omega)),
    (regs 8 rfl).trans live.machine, (regs 18 rfl).trans live.reader⟩

theorem EqualActive.put (live : EqualActive domain v w pc m) (i val : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst ∧ i ≠ 8 ∧ i ≠ 18) :
    EqualActive domain v (RV64.put w i val) pc m := by
  refine ⟨live.toFrame.put _ _ (ok.imp_right And.left), ?_, ?_⟩
  · have ne : 8 ≠ i := by rintro rfl; revert ok; decide
    exact (if_neg ne).trans live.machine
  have ne : 18 ≠ i := by rintro rfl; revert ok; decide
  exact (if_neg ne).trans live.reader

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
