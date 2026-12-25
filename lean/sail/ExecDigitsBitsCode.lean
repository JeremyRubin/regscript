import ExecBaseByte
import SourceBorrow

/-! DIGITS advances two equal bit cursors, one for byte addressing
  and the other for the shift. All digits have the same width and
  each one occupies one output byte. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace DigitsBits

def atByte (op : Alu) (w : Registers) :=
  let idx := op.shift (w 5) 3
  put (put w 7 idx) 7 (op.plus (w 12) idx)

def loaded (op : Alu) (w : Registers) (val : Nat) :=
  let pos := op.mask (w 10) 7
  let t := put (atByte op w) 6 val
  put (put t 28 pos) 28 (op.minus (w 17) pos)

def single (op : Alu) (w : Registers) :=
  let shift := op.subWord (w 28) (w 11)
  put (put w 7 shift) 6 (op.shift (w 6) shift)

def spanning (op : Alu) (w : Registers) (val : Nat) :=
  let extra := op.subWord (w 11) (w 28)
  let shift := op.subWord (w 17) extra
  let t := put (put w 7 val) 28 extra
  let t := put (put t 6 (op.leftWord (w 6) extra)) 28 shift
  let t := put t 7 (op.shift val shift)
  put t 6 (op.join (t 7) (t 6))

def advance (op : Alu) (w : Registers) :=
  let t := put (put w 6 (op.mask (w 6) (w 16))) 14 (op.plus (w 14) 1)
  put (put t 5 (op.plus (w 5) (w 11))) 10 (op.plus (w 10) (w 11))

end DigitsBits

open DigitsBits in
structure DigitsBits (code : List Insn) (start : Nat) : Prop where
  read : ∀ op w, runSegment code op 6 (start+409) w =
    .read 1 (op.plus (atByte op w 7) 0) fun val =>
      let t := loaded op w val
      if t 28 < w 11 then .tail (address (start+397)) t else .tail (address (start+415)) t
  one : ∀ op w, runSegment code op 3 (start+415) w =
    .tail (address (start+403)) (single op w)
  two : ∀ op w, runSegment code op 6 (start+397) w =
    .read 1 (op.plus (w 7) 1) fun val =>
      .tail (address (start+403)) (spanning op w val)
  store : ∀ op w, runSegment code op 6 (start+403) w =
    .write 1 (op.plus (w 14) 0) (op.byte (op.mask (w 6) (w 16))) (
      let t := advance op w
      if t 14 = w 15 then .tail (address (start+618)) t else .tail (address (start+409)) t)

namespace DigitsBits

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc start fuel ptr width count off i : Nat} {data : Bytes}

structure Cursor (domain : Nat → Prop) (v w : Registers) (pc : Nat) (m : RAM)
    (ptr off width count i : Nat) : Prop extends ByteCaller domain v w pc m where
  pos : w 10 = off
  cursor : w 5 = off
  size : w 11 = width
  src : w 12 = ptr
  length : w 13 = count
  dst : w 14 = base v+536 + i
  limit : w 15 = base v+536+count
  mask : w 16 = 2^width-1
  eight : w 17 = 8

theorem Cursor.put (cur : Cursor domain v w pc m ptr off width count i)
    (reg val : Nat) (ok : reg = 6 ∨ reg = 7 ∨ reg = 28) :
    Cursor domain v (RV64.put w reg val) pc m ptr off width count i := by
  rcases ok with rfl|rfl|rfl <;>
    exact ⟨⟨cur.toFrame.put _ _ (by decide), cur.machine, cur.dest, cur.reader⟩,
      cur.pos, cur.cursor, cur.size, cur.src, cur.length, cur.dst, cur.limit, cur.mask, cur.eight⟩

end DigitsBits

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
