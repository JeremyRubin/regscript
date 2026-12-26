import ExecBaseByte
import SourceReturn

/-! Read the low byte and bit offset of packed DIGITS. The high byte
  survives both reads and supplies the source selector after shifting
  away the top bit of the count. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

def digitSourceArgs (op : Alu) (w : Registers) (hi : Nat) :=
  let t := put (put w 11 hi) 11 (op.right hi 1)
  put (put t 12 (op.plus (w 2) 16)) 10 (op.plus (w 8) 0)

structure DigitsRead (code : List Insn) (start byte source : Nat) : Prop where
  low : ByteCall code (start+219) 1567 byte
  lowCheck : ∀ w, runSegment code rv 1 (start+223) w =
    if w 10 = 0 then .tail (address (start+423)) w else .tail (address (start+224)) w
  offset : ByteCall code (start+224) 1568 byte
  offsetCheck : ∀ w, runSegment code rv 1 (start+228) w =
    if w 10 = 0 then .tail (address (start+423)) w else .tail (address (start+229)) w
  args : ∀ op w, runSegment code op 6 (start+229) w =
    .read 1 (op.plus (w 2) 1583) fun hi =>
      runSegment code op 2 (start+233) (digitSourceArgs op w hi)
  call : Replay.callTarget code (start+233) = some (address source)
  room : address (start+235) < 2^64
  status : ∀ w, runSegment code rv 1 (start+235) w =
    if w 10 = 0 then .tail (address (start+423)) w else .tail (address (start+236)) w

namespace DigitsRead

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {start pc fuel byte source p total : Nat} {hi lo off : UInt8} {rest : List UInt8}

private theorem invoke (code : DigitsRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+229) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (room : v 10+352 ≤ 2^64) (high : readLE m 1 (base v+1583) = hi.toNat) :
    ∃ u, ByteCaller domain v u pc m ∧ u 10 = v 10 ∧ u 12 = base v+16 ∧
      SourceOp.Args u (start+235) (hi.toNat/2).toUInt8 ∧
      Link.AtPC text domain s (fuel+6) source u m := by
  let u := put (digitSourceArgs rv w hi.toNat) 1 (address (start+235))
  have held : Frame domain v u pc m := by
    unfold u digitSourceArgs
    iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  have := active.stack.top
  have := active.stack.fits 2
  have machine : u 10 = v 10 := by
    change rv.plus (w 8) 0 = _
    rw [active.machine]
    exact Nat.mod_eq_of_lt (active.stack.fits _)
  have out : u 12 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have sel : u 11 = (hi.toNat/2).toUInt8.toNat := by
    change hi.toNat >>> 1 = _
    rw [Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat_of_lt' (by
      have := hi.toNat_lt
      change hi.toNat/2 < 256
      omega)]
  refine ⟨u, ⟨held, active.machine, active.dest, active.reader⟩, machine, out,
    ⟨rfl, code.room, sel, by rw [machine]; exact room, by omega⟩, ?_⟩
  apply hit.then_segment image (by decide)
  rw [code.args, active.sp,
    show rv.plus (base v) 1583 = base v+1583 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => mapped i (by omega) (by omega)) high ?_
  rw [Replay.direct_call code.call]
  exact Link.Reaches.tail _ _ _ _

theorem run (code : DigitsRead (loadLinked text 0) start byte source)
    (leaf : Link.Leaf text byte rsByteBytes) (hit : Link.AtPC text domain s fuel (start+219) w m)
    (active : ByteCaller domain v w pc m) (mapped : Mapped domain 1648 (base v))
    (above : v 2 ≤ v 11) (room : v 10+352 ≤ 2^64)
    (header : Mapped domain 24 (v 11)) (wire : Mapped domain total p)
    (apart : p+total ≤ base v ∨ v 2 ≤ p)
    (input : OperandReader (v 11) p total m (lo::off::rest))
    (high : readLE m 1 (base v+1583) = hi.toNat) :
    let a := readRAM v 1568 total (off::rest) (readRAM v 1567 total (lo::off::rest) m)
    ∃ u n, ByteCaller domain v u pc a ∧ u 10 = v 10 ∧ u 12 = base v+16 ∧
      SourceOp.Args u (start+235) (hi.toNat/2).toUInt8 ∧
      readLE a 1 (base v+1583) = hi.toNat ∧ readLE a 1 (base v+1567) = lo.toNat ∧
      readLE a 1 (base v+1568) = off.toNat ∧ OperandReader (v 11) p total a rest ∧
      Link.AtPC text domain s n source u a := by
  let z := readRAM v 1567 total (lo::off::rest) m
  let a := readRAM v 1568 total (off::rest) z
  have := active.stack.top
  obtain ⟨r, first, low⟩ := code.low.run leaf hit active (by decide) above header (fun _ => wire) input
  have check := code.lowCheck r
  rw [show r 10 = 1 from first.result, if_neg (by decide)] at check
  have tail : OperandReader (v 11) p total z (off::rest) :=
    readRAM.tail input (by omega) (by omega)
  obtain ⟨t, second, offset⟩ := code.offset.run leaf (low.then_tail leaf.toImage (by decide) check)
    first.toByteCaller (by decide) above header (fun _ => wire) tail
  have test := code.offsetCheck t
  rw [show t 10 = 1 from second.result, if_neg (by decide)] at test
  have kept : readLE a 1 (base v+1583) = hi.toNat := by
    refine (read_same _ _ ?_).trans high
    intro i lo hi
    unfold a z
    rw [readRAM.keep _ (by omega) (by omega), readRAM.keep _ (by omega) (by omega)]
  have middle : readLE a 1 (base v+1567) = lo.toNat := by
    refine (read_same _ _ ?_).trans (show readLE z 1 (base v+1567) = lo.toNat from readRAM.value)
    exact fun i lo hi => readRAM.keep i (by omega) (by omega)
  obtain ⟨u, live, machine, dest, args, entered⟩ := code.invoke leaf.toImage
    (offset.then_tail leaf.toImage (by decide) test) second.toByteCaller mapped room kept
  exact ⟨u, _, live, machine, dest, args, kept, middle, readRAM.value,
    readRAM.tail tail (by omega) (by omega), entered⟩

theorem branch (code : DigitsRead (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+235) w m) :
    Link.AtPC text domain s (fuel+1) (if w 10 = 0 then start+423 else start+236) w m := by
  have test := code.status w
  split <;> rename_i zero
  · rw [if_pos zero] at test
    exact hit.then_tail image (by decide) test
  rw [if_neg zero] at test
  exact hit.then_tail image (by decide) test

end DigitsRead

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
