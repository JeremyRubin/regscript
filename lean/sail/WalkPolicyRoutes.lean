import WalkPolicyKind

/-! Packed POLICY tests slices, products and bank operations before
  the marker ranges. Record the live arguments at the resulting PC. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace PackedPolicy

def delta (op : Alu) (k n : Nat) := op.plus k (2^64-n)
def index (op : Alu) (k n : Nat) := op.mask (delta op k n) 255
def marked (op : Alu) (x : Nat) :=
  op.mask (op.shift (op.plus 0x40000 (2^64-0x3ff)) x) 1

def high (k : Nat) :=
  if 46 < k then 437 else if index rv k 24 < 12 then 437 else 466

def reserved (k : Nat) :=
  if index rv k 3 ≥ 18 then high k
  else if marked rv (delta rv k 3) = 0 then high k else 437

def bank (k : Nat) :=
  if 102 < index rv k 64 then reserved k else 417

def product (k : Nat) :=
  if rv.mask k 240 ≠ 176 then bank k else 366

def route (k : Nat) :=
  if delta rv k 22 < 2 then 235
  else if k = 12 then 366
  else if k ≠ 0 then product k else 235

def target (k : UInt8) :=
  if (ReleaseSliceFields.policyForm k).isSome then 235
  else if ReleaseProduct.handles k then 366
  else if 64 ≤ k.toNat ∧ k.toNat ≤ 166 then 417
  else if ReleaseControl.policyMarker k.toNat then 437 else 466

theorem route_eq (k : UInt8) : route k.toNat = target k :=
  (show ∀ i : Fin 256, route i.val = target (UInt8.ofFin i) by decide +kernel) k.toFin

def loaded (op : Alu) (w : Registers) (k : Nat) :=
  let t := put (put (put w 13 k) 12 (delta op k 22)) 15 (op.plus 0 2)
  put (put (put t 11 (op.plus (w 19) 0)) 10 (op.plus (w 18) 0)) 14 (op.plus (w 9) 0)

def bankRegs (op : Alu) (w : Registers) :=
  put (put (put w 12 (delta op (w 13) 64)) 12 (index op (w 13) 64)) 15 (op.plus 0 102)

def smallRegs (op : Alu) (w : Registers) :=
  let t := put w 12 (op.plus (w 10) 0)
  put (put (put t 10 (delta op (w 13) 3)) 15 (index op (w 13) 3)) 16 (op.plus 0 18)

def bitRegs (op : Alu) (w : Registers) :=
  let mask := op.plus 0x40000 (2^64-0x3ff)
  let t := put (put w 15 0x40000) 15 mask
  put (put t 10 (op.shift mask (w 10))) 10 (marked op (w 10))

def middleRegs (op : Alu) (w : Registers) :=
  put (put (put w 15 (delta op (w 13) 24)) 15 (index op (w 13) 24)) 16 (op.plus 0 12)

structure Switch (code : List Insn) (start : Nat) : Prop where
  read : ∀ op w, runSegment code op 7 (start+225) w =
    .read 1 (op.plus (w 2) 40) fun k =>
      let t := loaded op w k
      if delta op k 22 < op.plus 0 2 then .tail (address (start+235)) t
      else .tail (address (start+232)) t
  wide : ∀ op w, runSegment code op 2 (start+232) w =
    let t := put w 12 (op.plus 0 12)
    if w 13 = op.plus 0 12 then .tail (address (start+366)) t else .tail (address (start+234)) t
  scalar : ∀ w, runSegment code rv 1 (start+234) w =
    if w 13 ≠ 0 then .tail (address (start+363)) w else .tail (address (start+235)) w
  product : ∀ op w, runSegment code op 3 (start+363) w =
    let t := put (put w 12 (op.mask (w 13) 240)) 15 (op.plus 0 176)
    if op.mask (w 13) 240 ≠ op.plus 0 176 then .tail (address (start+413)) t
    else .tail (address (start+366)) t
  bank : ∀ op w, runSegment code op 4 (start+413) w =
    let t := bankRegs op w
    if op.plus 0 102 < index op (w 13) 64 then .tail (address (start+447)) t
    else .tail (address (start+417)) t
  small : ∀ op w, runSegment code op 5 (start+447) w =
    let t := smallRegs op w
    if index op (w 13) 3 ≥ op.plus 0 18 then .tail (address (start+459)) t
    else .tail (address (start+452)) t
  bit : ∀ op w, runSegment code op 5 (start+452) w =
    let t := bitRegs op w
    if marked op (w 10) = 0 then .tail (address (start+459)) t else .tail (address (start+457)) t
  marker : ∀ op w, runSegment code op 2 (start+457) w =
    .tail (address (start+437)) (put w 10 (op.plus 0 2))
  high : ∀ op w, runSegment code op 3 (start+459) w =
    let t := put (put w 15 (op.plus 0 46)) 10 (op.plus 0 2)
    if op.plus 0 46 < w 13 then .tail (address (start+437)) t else .tail (address (start+462)) t
  middle : ∀ op w, runSegment code op 4 (start+462) w =
    let t := middleRegs op w
    if index op (w 13) 24 < op.plus 0 12 then .tail (address (start+437)) t
    else .tail (address (start+466)) t

structure Live (domain : Nat → Prop) (v : Registers) (pc : Nat) (b k : UInt8)
    (w : Registers) (a : RAM) : Prop extends Frame domain v pc w a where
  dst : w 8 = lo b
  rd : w 11 = v 12
  kind : w 13 = k.toNat
  mode : w 14 = v 11
  machine : w 18 = v 10

def At (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (b k : UInt8) (a : RAM) (off : Nat) :=
  ∃ cost t, Live domain v pc b k t a ∧
    (if off = 437 then t 10 = 2 else (if off = 466 then t 12 else t 10) = v 10) ∧
    Link.AtPC text domain s cost (start+off) t a

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}

theorem Live.set (live : Live domain v pc b k w a) (i x : Nat)
    (reg : i = 10 ∨ i = 12 ∨ i = 15 ∨ i = 16) : Live domain v pc b k (put w i x) a := by
  rcases reg with rfl | rfl | rfl | rfl <;>
    exact ⟨live.toFrame.write _ _ (by decide), live.dst, live.rd, live.kind, live.mode, live.machine⟩

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
