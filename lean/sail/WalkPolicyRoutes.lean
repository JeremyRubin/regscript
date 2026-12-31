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
  if 46 < k then 144 else if index rv k 24 < 12 then 144 else 482

def reserved (k : Nat) :=
  if index rv k 3 ≥ 18 then high k
  else if marked rv (delta rv k 3) = 0 then high k else 144

def bank (k : Nat) :=
  if 102 < index rv k 64 then reserved k else 450

def product (k : Nat) :=
  if rv.mask k 240 ≠ 176 then bank k else 407

def route (k : Nat) :=
  if delta rv k 22 < 2 then 313
  else if k = 12 then 407
  else if k ≠ 0 then product k else 313

def target (k : UInt8) :=
  if (ReleaseSliceFields.policyForm k).isSome then 313
  else if ReleaseProduct.handles k then 407
  else if 64 ≤ k.toNat ∧ k.toNat ≤ 166 then 450
  else if ReleaseControl.policyMarker k.toNat then 144 else 482

theorem route_eq (k : UInt8) : route k.toNat = target k :=
  (show ∀ i : Fin 256, route i.val = target (UInt8.ofFin i) by decide +kernel) k.toFin

abbrev extensionKind (k : UInt8) := k = 0x30 ∨ k = 0x32

def classify (op : Alu) (w : Registers) (k : Nat) :=
  put (put (put w 12 k) 10 (op.mask k 253)) 11 (op.plus 0 48)

def loaded (op : Alu) (w : Registers) :=
  let t := put (put w 14 (delta op (w 12) 22)) 15 (op.plus 0 2)
  put (put (put t 11 (op.plus (w 18) 0)) 10 (op.plus (w 19) 0)) 13 (op.plus (w 9) 0)

def bankRegs (op : Alu) (w : Registers) :=
  put (put (put w 14 (delta op (w 12) 64)) 14 (index op (w 12) 64)) 15 (op.plus 0 102)

def smallRegs (op : Alu) (w : Registers) :=
  put (put (put w 10 (delta op (w 12) 3)) 11 (index op (w 12) 3)) 13 (op.plus 0 18)

def bitRegs (op : Alu) (w : Registers) :=
  let mask := op.plus 0x40000 (2^64-0x3ff)
  let t := put (put w 11 0x40000) 11 mask
  put (put t 10 (op.shift mask (w 10))) 10 (marked op (w 10))

def middleRegs (op : Alu) (w : Registers) :=
  let t := put w 13 (op.plus (w 12) 0)
  put (put (put t 12 (delta op (w 12) 24)) 11 (index op (w 12) 24)) 12 (op.plus 0 12)

structure Switch (code : List Insn) (start : Nat) : Prop where
  read : ∀ op w, runSegment code op 4 (start+245) w =
    .read 1 (op.plus (w 2) 24) fun k =>
      let t := classify op w k
      if op.mask k 253 ≠ op.plus 0 48 then .tail (address (start+304)) t
      else .tail (address (start+249)) t
  ordinary : ∀ op w, runSegment code op 6 (start+304) w =
    let t := loaded op w
    if delta op (w 12) 22 < op.plus 0 2 then .tail (address (start+313)) t
    else .tail (address (start+310)) t
  wide : ∀ op w, runSegment code op 2 (start+310) w =
    let t := put w 14 (op.plus 0 12)
    if w 12 = op.plus 0 12 then .tail (address (start+407)) t else .tail (address (start+312)) t
  scalar : ∀ w, runSegment code rv 1 (start+312) w =
    if w 12 ≠ 0 then .tail (address (start+404)) w else .tail (address (start+313)) w
  product : ∀ op w, runSegment code op 3 (start+404) w =
    let t := put (put w 14 (op.mask (w 12) 240)) 15 (op.plus 0 176)
    if op.mask (w 12) 240 ≠ op.plus 0 176 then .tail (address (start+446)) t
    else .tail (address (start+407)) t
  bank : ∀ op w, runSegment code op 4 (start+446) w =
    let t := bankRegs op w
    if op.plus 0 102 < index op (w 12) 64 then .tail (address (start+463)) t
    else .tail (address (start+450)) t
  small : ∀ op w, runSegment code op 4 (start+463) w =
    let t := smallRegs op w
    if index op (w 12) 3 ≥ op.plus 0 18 then .tail (address (start+474)) t
    else .tail (address (start+467)) t
  bit : ∀ op w, runSegment code op 5 (start+467) w =
    let t := bitRegs op w
    if marked op (w 10) = 0 then .tail (address (start+474)) t else .tail (address (start+472)) t
  marker : ∀ op w, runSegment code op 2 (start+472) w =
    .tail (address (start+144)) (put w 10 (op.plus 0 2))
  high : ∀ op w, runSegment code op 3 (start+474) w =
    let t := put (put w 11 (op.plus 0 46)) 10 (op.plus 0 2)
    if op.plus 0 46 < w 12 then .tail (address (start+144)) t else .tail (address (start+477)) t
  middle : ∀ op w, runSegment code op 5 (start+477) w =
    let t := middleRegs op w
    if index op (w 12) 24 < op.plus 0 12 then .tail (address (start+144)) t
    else .tail (address (start+482)) t

structure Live (domain : Nat → Prop) (v : Registers) (pc : Nat) (b k : UInt8)
    (w : Registers) (a : RAM) : Prop extends Frame domain v pc w a where
  dst : w 13 = lo b
  rd : w 11 = v 12
  kind : w 12 = k.toNat
  mode : w 8 = v 11
  machine : w 19 = v 10
  backup : w 9 = lo b ∧ w 18 = v 12

/-- The marker mask consumes the argument registers. The common policy
  route reloads arguments from their saved copies. -/
structure SharedLive (domain : Nat → Prop) (v : Registers) (pc : Nat) (b k : UInt8)
    (w : Registers) (a : RAM) : Prop extends Frame domain v pc w a where
  dst : w 9 = lo b
  rd : w 18 = v 12
  kind : w 13 = k.toNat
  mode : w 8 = v 11
  machine : w 19 = v 10

def At (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (b k : UInt8) (a : RAM) (off : Nat) :=
  ∃ cost t, (if off = 144 then Frame domain v pc t a
      else if off = 482 then SharedLive domain v pc b k t a else Live domain v pc b k t a) ∧
    (if off = 144 then t 10 = 2 else if off = 482 then True else t 10 = v 10) ∧
    Link.AtPC text domain s cost (start+off) t a

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}

theorem Live.set (live : Live domain v pc b k w a) (i x : Nat)
    (reg : i = 10 ∨ i = 14 ∨ i = 15) : Live domain v pc b k (put w i x) a := by
  rcases reg with rfl | rfl | rfl <;>
    exact ⟨live.toFrame.write _ _ (by decide), live.dst, live.rd, live.kind, live.mode,
      live.machine, live.backup⟩

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
