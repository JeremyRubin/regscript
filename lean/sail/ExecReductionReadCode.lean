import ExecBaseCaller
import SourceReturn

/-! The packed reduction reads one source byte and one flags byte.
  A signed test selects scalar or vector input. The checked mode index
  then selects one of six linked reduction loops. -/
namespace RegScript.RV64.SailProof.BaseOp

noncomputable section

inductive ReductionEncoding (x y : UInt8) : List UInt8 → UInt8 → UInt8 → UInt8 → Bool → Prop where
  | short (tag : x ≥ 128) : ReductionEncoding x y [] (x%128) (y/8) (y%8) true
  | long (flags : UInt8) (tag : ¬x ≥ 128) :
      ReductionEncoding x y [flags] x y flags (decide (y ≥ 32 ∨ flags ≥ 8))

def reductionOffset : Nat → Nat
  | 0 => 421
  | 1 => 594
  | 2 => 559
  | 3 => 575
  | 4 => 547
  | 5 => 607
  | _ => 738

def reductionSlot (i : Fin 6) := 0x1c064 + 4 * i.val

def ReductionTable (domain : Nat → Prop) (m : RAM) (start : Nat) :=
  ∀ i : Fin 6, Mapped domain 4 (reductionSlot i) ∧
    readLE m 4 (reductionSlot i) = address (start+reductionOffset i.val) ∧
      address (start+reductionOffset i.val) < 2^31

theorem ReductionTable.ofData {domain : Nat → Prop} {m : RAM} {bytes : List Nat} {start : Nat}
    (rom : Link.Rodata domain 0x1bca0 bytes m) (within : 988 ≤ bytes.length)
    (words : ∀ i : Fin 6, readLE (Link.dataBytes bytes) 4 (964 + 4 * i.val) =
      address (start+reductionOffset i.val) ∧ address (start+reductionOffset i.val) < 2^31) :
    ReductionTable domain m start := by
  intro i
  obtain ⟨mapped, word⟩ := rom.load (offset := 964 + 4 * i.val) (n := 4) (by omega)
  rw [← Nat.add_assoc] at mapped word
  exact ⟨mapped, word.trans (words i).1, (words i).2⟩

namespace ReductionRead

def mode (op : Alu) (w : Registers) :=
  let n := op.left (w 10) 57
  put (put (put w 12 n) 12 (op.right n 60)) 11 (op.plus 0 5)

def index (op : Alu) (w : Registers) :=
  op.plus (op.plus 0x1c000 100) (op.left (w 12) 2)

def inputs (op : Alu) (w : Registers) (q src dest p len : Nat) :=
  let t := put (put (put w 13 q) 11 src) 12 (op.left (w 12) 2)
  let t := put (put (put t 14 0x1c000) 14 (op.plus 0x1c000 100)) 12 (index op w)
  put (put (put t 12 (op.signed 32 dest)) 18 p) 14 len

end ReductionRead

open ReductionRead in
structure ReductionRead (code : List Insn) (start byte source : Nat) : Prop where
  present : ∀ w, runSegment code rv 1 (start+41) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+42)) w
  pair : ByteCall code (start+42) 1559 byte
  checked : ∀ w, runSegment code rv 1 (start+46) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+47)) w
  format : ∀ op w, runSegment code op 2 (start+47) w =
    .read 1 (op.plus (w 2) 1583) fun b =>
      let t := put w 10 (op.signed 8 b)
      if op.signedKey (t 10) < op.signedKey 0 then .tail (address (start+393)) t
      else .tail (address (start+49)) t
  compact : ∀ op w, runSegment code op 5 (start+393) w =
    .read 1 (op.plus (w 2) 1559) fun y =>
      let flags := op.mask y 7
      let sel := op.right y 3
      let t := put (put (put w 11 y) 12 flags) 11 sel
      .write 1 (op.plus (w 2) 1558) (op.byte flags) <|
      .write 1 (op.plus (w 2) 1559) (op.byte sel) <|
      .tail (address (start+398)) t
  flag : ByteCall code (start+49) 1558 byte
  valid : ∀ w, runSegment code rv 1 (start+53) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+54)) w
  modeTest : ∀ op w, runSegment code op 3 (start+54) w =
    .read 1 (op.plus (w 2) 1558) fun b =>
      let t := put (put w 10 b) 11 (op.plus 0 7)
      if op.plus 0 7 < b then .tail (address (start+60)) t else .tail (address (start+57)) t
  canonical : ∀ op w, runSegment code op 3 (start+57) w =
    .read 1 (op.plus (w 2) 1559) fun y =>
      let t := put (put w 10 y) 11 (op.plus 0 32)
      if y < op.plus 0 32 then .tail (address (start+738)) t else .tail (address (start+60)) t
  left : ∀ op w, runSegment code op 2 (start+60) w =
    .read 1 (op.plus (w 2) 1583) fun x => .tail (address (start+398)) (put w 10 x)
  leftArgs : ∀ op w, runSegment code op 3 (start+398) w =
    let t := put (put w 11 (op.mask (w 10) 127)) 12 (op.plus (w 2) 8)
    .tail (address (start+401)) (put t 10 (op.plus (w 8) 0))
  leftCall : Replay.callTarget code (start+401) = some (address source)
  leftRoom : address (start+403) < 2^64
  first : ∀ w, runSegment code rv 1 (start+403) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+404)) w
  kind : ∀ op w, runSegment code op 2 (start+404) w =
    .read 1 (op.plus (w 2) 1558) fun b =>
      let t := put w 10 (op.signed 8 b)
      if op.signedKey (t 10) < op.signedKey 0 then .tail (address (start+512)) t
      else .tail (address (start+406)) t
  scalar : ∀ op w, runSegment code op 1 (start+406) w =
    .tail (address (start+407)) (put w 10 (op.mask (w 10) 255))
  args : ∀ op w, runSegment code op 3 (start+512) w =
    .read 1 (op.plus (w 2) 1559) fun src =>
      let t := put (put w 11 src) 12 (op.plus (w 2) 1560)
      .tail (address (start+515)) (put t 10 (op.plus (w 8) 0))
  call : Replay.callTarget code (start+515) = some (address source)
  room : address (start+517) < 2^64
  right : ∀ w, runSegment code rv 1 (start+517) w =
    if w 10 = 0 then .tail (address (start+739)) w else .tail (address (start+518)) w
  lengths : ∀ op w, runSegment code op 3 (start+518) w =
    .read 8 (op.plus (w 2) 1568) fun y =>
    .read 8 (op.plus (w 2) 16) fun x =>
      let t := put (put w 10 y) 11 x
      if y ≠ x then .tail (address (start+738)) t else .tail (address (start+521)) t
  reload : ∀ op w, runSegment code op 2 (start+521) w =
    .read 1 (op.plus (w 2) 1558) fun b => .tail (address (start+407)) (put w 10 b)
  guard : ∀ op w, runSegment code op 4 (start+407) w =
    let t := mode op w
    if t 11 < t 12 then .tail (address (start+738)) t else .tail (address (start+411)) t
  jump : ∀ op w, runSegment code op 10 (start+411) w =
    .read 8 (op.plus (w 2) 1560) fun q =>
    .read 1 (op.plus (w 2) 1559) fun src =>
    .read 4 (op.plus (index op w) 0) fun dest =>
    .read 8 (op.plus (w 2) 8) fun p =>
    .read 8 (op.plus (w 2) 16) fun len =>
      let t := inputs op w q src dest p len
      dispatch code.length (jalrTarget (t 12) 0) t (runSegment code op 0)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BaseOp
