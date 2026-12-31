import ExecJoinBitsReadLength
import SourceReturn

/-! The packed reduction reads one source byte and one flags byte.
  A signed test selects scalar or vector input. The checked mode index
  then selects one of six linked reduction loops. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

def ReductionScratch (v : Registers) (a m : RAM) :=
  ∀ i, (i ≠ base v+1559 ∧ i ≠ base v+1583) → (i < v 11+16 ∨ v 11+24 ≤ i) → a i = m i

def reductionOffset : Nat → Nat
  | 0 => 70
  | 1 => 545
  | 2 => 510
  | 3 => 526
  | 4 => 498
  | 5 => 558
  | _ => 365

def reductionSlot (i : Fin 6) := 0x1b8a0 + 4 * i.val

def ReductionTable (domain : Nat → Prop) (m : RAM) (start : Nat) :=
  ∀ i : Fin 6, Mapped domain 4 (reductionSlot i) ∧
    readLE m 4 (reductionSlot i) = address (start+reductionOffset i.val) ∧
      address (start+reductionOffset i.val) < 2^31

theorem ReductionTable.ofData {domain : Nat → Prop} {m : RAM} {bytes : List Nat} {start : Nat}
    (rom : Link.Rodata domain 0x1b4f0 bytes m) (within : 968 ≤ bytes.length)
    (words : ∀ i : Fin 6, readLE (Link.dataBytes bytes) 4 (944 + 4 * i.val) =
      address (start+reductionOffset i.val) ∧ address (start+reductionOffset i.val) < 2^31) :
    ReductionTable domain m start := by
  intro i
  obtain ⟨mapped, word⟩ := rom.load (offset := 944 + 4 * i.val) (n := 4) (by omega)
  rw [← Nat.add_assoc] at mapped word
  exact ⟨mapped, word.trans (words i).1, (words i).2⟩

namespace ReductionRead

def mode (op : Alu) (w : Registers) :=
  let n := op.left (w 10) 57
  put (put (put w 12 n) 12 (op.right n 60)) 11 (op.plus 0 5)

def index (op : Alu) (w : Registers) :=
  op.plus (op.plus 0x1c000 (2^64-1888)) (op.left (w 12) 2)

def inputs (op : Alu) (w : Registers) (q src dest p len : Nat) :=
  let t := put (put (put w 19 q) 11 src) 12 (op.left (w 12) 2)
  let t := put (put (put t 13 0x1c000) 13 (op.plus 0x1c000 (2^64-1888))) 12 (index op w)
  put (put (put t 12 (op.signed 32 dest)) 18 p) 20 len

end ReductionRead

open ReductionRead in
structure ReductionRead (code : List Insn) (start byte source : Nat) : Prop where
  first : ∀ w, runSegment code rv 1 (start+42) w =
    if w 10 = 0 then .tail (address (start+688)) w else .tail (address (start+43)) w
  selector : ByteCall code (start+43) 1583 byte
  present : ∀ w, runSegment code rv 1 (start+47) w =
    if w 10 = 0 then .tail (address (start+688)) w else .tail (address (start+48)) w
  flag : ByteCall code (start+48) 1559 byte
  valid : ∀ w, runSegment code rv 1 (start+52) w =
    if w 10 = 0 then .tail (address (start+688)) w else .tail (address (start+53)) w
  kind : ∀ op w, runSegment code op 2 (start+53) w =
    .read 1 (op.plus (w 2) 1559) fun b =>
      let t := put w 10 (op.signed 8 b)
      if op.signedKey (t 10) < op.signedKey 0 then .tail (address (start+453)) t
      else .tail (address (start+55)) t
  scalar : ∀ op w, runSegment code op 1 (start+55) w =
    .tail (address (start+56)) (put w 10 (op.mask (w 10) 255))
  args : ∀ op w, runSegment code op 3 (start+453) w =
    .read 1 (op.plus (w 2) 1583) fun src =>
      let t := put (put w 11 src) 12 (op.plus (w 2) 1560)
      .tail (address (start+456)) (put t 10 (op.plus (w 8) 0))
  call : Replay.callTarget code (start+456) = some (address source)
  room : address (start+458) < 2^64
  right : ∀ w, runSegment code rv 1 (start+458) w =
    if w 10 = 0 then .tail (address (start+688)) w else .tail (address (start+459)) w
  lengths : ∀ op w, runSegment code op 3 (start+459) w =
    .read 8 (op.plus (w 2) 1568) fun y =>
    .read 8 (op.plus (w 2) 16) fun x =>
      let t := put (put w 10 y) 11 x
      if y ≠ x then .tail (address (start+365)) t else .tail (address (start+462)) t
  reload : ∀ op w, runSegment code op 2 (start+462) w =
    .read 1 (op.plus (w 2) 1559) fun b => .tail (address (start+56)) (put w 10 b)
  guard : ∀ op w, runSegment code op 4 (start+56) w =
    let t := mode op w
    if t 11 < t 12 then .tail (address (start+365)) t else .tail (address (start+60)) t
  jump : ∀ op w, runSegment code op 10 (start+60) w =
    .read 8 (op.plus (w 2) 1560) fun q =>
    .read 1 (op.plus (w 2) 1583) fun src =>
    .read 4 (op.plus (index op w) 0) fun dest =>
    .read 8 (op.plus (w 2) 8) fun p =>
    .read 8 (op.plus (w 2) 16) fun len =>
      let t := inputs op w q src dest p len
      dispatch code.length (jalrTarget (t 12) 0) t (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
