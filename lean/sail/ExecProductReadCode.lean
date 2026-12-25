import ExecProductEntryCode
import RegScript.ReleaseWords

/-! All four product operands use the same stack slots. After the
  multiplication the first addend replaces the kind in s3, so the
  source reader tracks that register without assuming its value. -/
namespace RegScript.RV64.SailProof.ProductOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

inductive Operand where
  | left | right | add1 | add2
  deriving DecidableEq

def Operand.start : Operand → Nat
  | .left => 38 | .right => 76 | .add1 => 136 | .add2 => 174

def Operand.reg : Operand → Nat
  | .left => 21 | .right => 10 | .add1 => 19 | .add2 => 10

def Operand.done : Operand → Nat
  | .left => 76 | .right => 114 | .add1 => 174 | .add2 => 222

structure Context (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v w pc m where
  machine : w 9 = v 10
  dest : w 8 = v 13
  reader : w 18 = v 11

structure Span (domain : Nat → Prop) (v : Registers) (m : RAM) (p : Nat) (xs : Bytes) : Prop where
  pointer : readLE m 8 (base v+16) = p
  size : readLE m 8 (base v+24) = xs.length
  value : SourceOp.Borrow domain m p xs

def byteArgs (op : Alu) (w : Registers) :=
  put (put w 11 (op.plus (w 2) 39)) 10 (op.plus (w 18) 0)

def sourceArgs (op : Alu) (w : Registers) (sel : Nat) :=
  put (put (put w 11 sel) 12 (op.plus (w 2) 16)) 10 (op.plus (w 9) 0)

structure ReadCode (code : List Insn) (product site byte source : Nat) : Prop where
  setup : ∀ op w, runSegment code op 4 site w =
    runSegment code op 2 (site+2) (byteArgs op w)
  read : Replay.callTarget code (site+2) = some (address byte)
  valid : ∀ w, runSegment code rv 1 (site+4) w =
    if w 10 = 0 then .tail (address (product+199)) w else .tail (address (site+5)) w
  args : ∀ op w, runSegment code op 5 (site+5) w =
    .read 1 (op.plus (w 2) 39) fun x =>
      runSegment code op 2 (site+8) (sourceArgs op w x)
  call : Replay.callTarget code (site+8) = some (address source)
  room : address (site+10) < 2^64
  status : ∀ w, runSegment code rv 1 (site+10) w =
    if w 10 = 0 then .tail (address (product+199)) w else .tail (address (site+11)) w

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ProductOp
