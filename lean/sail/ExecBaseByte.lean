import ExecBaseEntry
import VerifierOperandReader
import RegScript.RV.Transfer

/-! Run the linked rs_byte calls which read a base operand into
  a stack byte. On exhaustion the reader and stack remain untouched.
  A successful read advances the cursor and stores exactly one byte. -/
namespace RegScript.RV64.SailProof.BaseOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w u : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc site pos byte fuel p len : Nat} {bs : List UInt8} {b : UInt8}

structure ByteCall (code : List Insn) (site pos byte : Nat) : Prop where
  setup : ∀ op w, runSegment code op 2 site w =
    .tail (address (site+2)) (put (put w 11 (op.plus (w 2) pos)) 10 (op.plus (w 18) 0))
  call : Replay.callTarget code (site+2) = some (address byte)

def readRAM (v : Registers) (pos len : Nat) (bs : List UInt8) (m : RAM) :=
  operandByteRAM (v 11) (base v+pos) len bs m

theorem readRAM.keep (i : Nat) (away : i ≠ base v+pos)
    (cursor : i < v 11+16 ∨ v 11+24 ≤ i) : readRAM v pos len bs m i = m i := by
  cases bs with
  | nil => rfl
  | cons b bs =>
    dsimp only [readRAM, operandByteRAM, OperandReader.advance]
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]

theorem readRAM.value :
    readLE (readRAM v pos len (b::bs) m) 1 (base v+pos) = b.toNat :=
  read_store _ _ _ _ b.toNat_lt

theorem readRAM.tail (input : OperandReader (v 11) p len m bs)
    (below : base v+pos < v 11) (safe : base v+pos < p ∨ p+len ≤ base v+pos) :
    OperandReader (v 11) p len (readRAM v pos len bs m) bs.tail := by
  cases bs with
  | nil => exact input
  | cons b bs => exact input.byte _ (.inl below) safe

/-- Once the operands have been decoded, the reader register is free
    for the reduction loops. The writer still needs the machine and destination. -/
structure Writer (domain : Nat → Prop) (v u : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v u pc m where
  machine : u 8 = v 10
  dest : u 9 = v 13

structure ByteCaller (domain : Nat → Prop) (v u : Registers) (pc : Nat) (m : RAM) : Prop
    extends Frame domain v u pc m where
  machine : u 8 = v 10
  dest : u 9 = v 13
  reader : u 18 = v 11

theorem ByteCaller.writer (active : ByteCaller domain v w pc m) : Writer domain v w pc m :=
  ⟨active.toFrame, active.machine, active.dest⟩

theorem Active.byteCaller (active : Active domain v w pc m) : ByteCaller domain v w pc m :=
  ⟨active.toFrame, active.machine, active.dest, active.reader⟩

structure ByteBack (domain : Nat → Prop) (v u : Registers) (pc : Nat)
    (m : RAM) (bs : List UInt8) : Prop extends ByteCaller domain v u pc m where
  result : u 10 = if bs.head?.isSome then 1 else 0

theorem ByteCall.run (code : ByteCall (loadLinked text 0) site pos byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel site w m) (active : ByteCaller domain v w pc m)
    (localSlot : pos < 1584) (above : v 2 ≤ v 11)
    (header : Mapped domain 24 (v 11)) (wire : bs ≠ [] → Mapped domain len p)
    (input : OperandReader (v 11) p len m bs) :
    let a := readRAM v pos len bs m
    ∃ u, ByteBack domain v u pc a bs ∧ Link.AtPC text domain s (fuel+16) (site+4) u a := by
  have setup := hit.then_tail leaf.toImage (by decide) (code.setup rv w)
  have call := setup.then_tail leaf.toImage (by decide) (Replay.direct_call code.call _)
  let t := put (put (put w 11 (rv.plus (w 2) pos)) 10 (rv.plus (w 18) 0)) 1 (address (site+4))
  have stack := active.stack
  have := stack.top
  have := stack.fits 2
  have rd : t 10 = v 11 := by
    change rv.plus (w 18) 0 = _
    rw [active.reader]
    exact Nat.mod_eq_of_lt (stack.fits 11)
  have dst : t 11 = base v+pos := by
    change rv.plus (w 2) pos = _
    rw [active.sp]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨_, steps, ready, ram⟩ := call
  obtain ⟨u, keep, value, done, more, ready'⟩ := verifier_byte (v := t) (pc := site+4)
    leaf ready ram rfl (rd.symm ▸ header) wire (rd.symm ▸ input) (by omega)
  rw [rd, dst] at ready'
  have frame : Frame domain v t pc m := by
    unfold t
    iterate 3 refine Frame.put ?_ _ _ (by decide)
    exact active.toFrame
  refine ⟨u, ⟨⟨frame.keep keep ?_, (keep 8 rfl).trans active.machine,
    (keep 9 rfl).trans active.dest, (keep 18 rfl).trans active.reader⟩, value⟩,
    done, steps.append more, ready'⟩
  exact fun i lo hi => readRAM.keep i (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
