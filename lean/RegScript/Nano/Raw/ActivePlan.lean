import RegScript.Nano.Raw.Active
import RegScript.Nano.Raw.ActivePins

namespace RegScript.NanoBase.RawSpend.Active
open Std.Tactic.BVDecide ReleaseHost Symbolic

/-- The public projection is fixed by lengths. The stream length is a
separate parameter to specialize, and no stream bits enter this frame. -/
structure Shape where
  tx : TransactionFields.Shape
  item : Nat
  control : Nat
  annex : Option Nat

def shape (tx : Host.Tx) (item control : Bytes) (annex : Option Bytes) : Shape :=
  ⟨TransactionFields.shape tx, item.length, control.length, annex.map List.length⟩

structure Public (s : Shape) where
  tx : Frame (TransactionFields.total s.tx*8)
  paths : Fin s.tx.inputs.length → PathPins
  item : Frame (s.item*8)
  control : Frame (s.control*8)
  annex : Frame (s.annex.getD 0*8)
  ticks : Frame 32

def encode (tx : Host.Tx) (idx : UInt32) (paths : Paths tx)
    (item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    Public (shape tx item control annex) :=
  ⟨TransactionFields.encode tx idx,
   fun i => PathPins.encode (paths ⟨i.val,by simpa [shape, TransactionFields.shape] using i.isLt⟩),
   byteBits _ item, byteBits _ control, byteBits _ (annex.getD []), wordBits ticks.toBitVec⟩

private def readPaths (tx : Host.Tx) (ps : Fin len → PathPins) : Paths tx :=
  fun i => if h : i.val < len then (ps ⟨i.val,h⟩).read else none

private theorem readPaths_eq (tx : Host.Tx) (paths : Paths tx) :
    readPaths tx (fun i : Fin (TransactionFields.shape tx).inputs.length =>
      PathPins.encode (paths ⟨i.val,by simpa [TransactionFields.shape] using i.isLt⟩)) = paths := by
  funext i
  have h : i.val < (TransactionFields.shape tx).inputs.length := by
    simp [TransactionFields.shape]
  rw [readPaths, dif_pos h, PathPins.read_eq]

private def readAnnex (len : Option Nat) (f : Frame (len.getD 0*8)) : Option Bytes :=
  len.map fun _ => (readBytes f).toList

private theorem readAnnex_eq (a : Option Bytes) :
    readAnnex (a.map List.length) (byteBits _ (a.getD [])) = a := by
  cases a with
  | none => rfl
  | some a => exact congrArg some (readBytes_eq a rfl)

/-- First decode the public pins, including the actual selected index
and available path depths. The resulting closed body may depend on
these values, but is shared by every stream of the chosen length. -/
def specialize (decode : Decoder) (n : Nat) (p : Public s) : BVExpr 161 :=
  let tx := TransactionFields.transaction s.tx p.tx
  expression decode tx (TransactionFields.selected s.tx p.tx) (readPaths tx p.paths) n
    (readBytes p.item).toList (readBytes p.control).toList (readAnnex s.annex p.annex)
    ⟨CandidateProbe.bits p.ticks⟩

theorem specialize_eq (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : Paths tx)
    (n : Nat) (item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    specialize decode n (encode tx idx paths item control annex ticks) =
      expression decode tx idx paths n item control annex ticks := by
  simp only [specialize, encode, shape, TransactionFields.selected_eq,
    readBytes_eq item rfl, readBytes_eq control rfl, readAnnex_eq, wordBits_eq]
  rw [TransactionFields.transaction_eq, readPaths_eq]

/-- The stream layout is independent of the values on the public pins.
Arbitrary initial output and scratch contents do not affect any of the
161 receipt bits. -/
theorem staged_program_eq (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : Paths tx)
    (w : Vector UInt8 n) (item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    let e := specialize decode n (encode tx idx paths item control annex ticks)
    ∀ f, (ReceiptBody.stream n e).get f = ReceiptBody.streamBits w →
      ∃ g, run (ReceiptBody.body n e) f = some g ∧
        FinalReceipt.decode (CandidateProbe.bits ((ReceiptBody.output n e).get g)) =
          BaseMode.active decode tx idx ([w.toList,item,control] ++ annex.toList) paths ticks := by
  rw [specialize_eq]
  intro e f input
  obtain ⟨g, ran, out⟩ := ReceiptBody.run_eq e w f input
  exact ⟨g, ran, (congrArg FinalReceipt.decode out).trans
    (expression_eq decode tx idx paths w item control annex ticks)⟩

end RegScript.NanoBase.RawSpend.Active
