import ExecBaseByte

/-! READ, SIGHASH and DIGITS all begin with a single byte. -/
namespace RegScript.RV64.SailProof.BaseOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc start byte fuel p len kind : Nat} {bs : List UInt8}

def bytePos (kind : Nat) := if kind = 9 then 1583 else 8

def firstByte (kind : Nat) := kind = 0 ∨ kind = 9

structure ByteCode (code : List Insn) (start byte : Nat) : Prop where
  read : ByteCall code (start+100) 8 byte
  sighash : ByteCall code (start+82) 8 byte
  digits : ByteCall code (start+197) 1583 byte
  readCheck : ∀ op w, runSegment code op 3 (start+104) w =
    let t := put (put w 11 (op.plus (w 10) 0)) 10 (op.plus 0 0)
    if t 11 = 0 then .tail (address (start+739)) t else .tail (address (start+107)) t
  sighashCheck : ∀ w, runSegment code rv 1 (start+86) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+87)) w
  digitsCheck : ∀ w, runSegment code rv 1 (start+201) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+202)) w
  zero : ∀ op w, runSegment code op 1 (start+738) w =
    .tail (address (start+739)) (put w 10 (op.plus 0 0))

theorem ByteCode.first (code : ByteCode (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes) (family : firstByte kind)
    (hit : Link.AtPC text domain s fuel (start+offset kind) w m)
    (active : Active domain v w pc m)
    (above : v 2 ≤ v 11) (header : Mapped domain 24 (v 11))
    (wire : bs ≠ [] → Mapped domain len p) (input : OperandReader (v 11) p len m bs) :
    let a := readRAM v (bytePos kind) len bs m
    ∃ u cost, ByteBack domain v u pc a bs ∧
      Link.AtPC text domain s cost (start+offset kind+4) u a := by
  have enter {site pos k : Nat} {t : Registers} (call : ByteCall (loadLinked text 0) site pos byte)
      (low : pos < 1584) (atCall : Link.AtPC text domain s k site t m)
      (args : ByteCaller domain v t pc m) :
      let a := readRAM v pos len bs m
      ∃ u cost, ByteBack domain v u pc a bs ∧ Link.AtPC text domain s cost (site+4) u a := by
    obtain ⟨u, back, out⟩ := call.run leaf atCall args low above header wire input
    exact ⟨u, _, back, out⟩
  rcases family with rfl | rfl
  · exact enter code.read (by decide) hit active.byteCaller
  · exact enter code.digits (by decide) hit active.byteCaller

theorem ByteCode.empty (code : ByteCode (loadLinked text 0) start byte)
    (image : Link.Image text) (layout : Layout (loadLinked text 0) start)
    (family : firstByte kind) (back : ByteBack domain v w pc m [])
    (hit : Link.AtPC text domain s fuel (start+offset kind+4) w m) :
    ∃ u cost, Preserved v u ∧ u 10 = 0 ∧ Link.AtPC text domain s cost pc u m := by
  have no : w 10 = 0 := back.result
  have finish {t : Registers} {n : Nat} (frame : Frame domain v t pc m)
      (zero : t 10 = 0) (out : Link.AtPC text domain s n (start+739) t m) :
      ∃ u cost, Preserved v u ∧ u 10 = 0 ∧ Link.AtPC text domain s cost pc u m := by
    obtain ⟨u, kept, value, done⟩ := frame.finish layout image out
    exact ⟨u, _, kept, value.trans zero, done⟩
  rcases family with rfl | rfl
  · have test := code.readCheck rv w
    dsimp only at test
    rw [if_pos (show put (put w 11 (rv.plus (w 10) 0)) 10 (rv.plus 0 0) 11 = 0 by
      rw [no]; rfl)] at test
    have next := hit.then_tail image (by decide) test
    exact finish ((back.put 11 _ (by decide)).put 10 _ (by decide)) rfl next
  · have test := code.digitsCheck w
    rw [if_pos no] at test
    exact finish back.toFrame no (hit.then_tail image (by decide) test)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
