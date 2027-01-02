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

def high (k : Nat) :=
  if 43 < k then 154 else if delta rv k 37 < 5 then 154 else 621

def reserved (k : Nat) :=
  if delta rv k 24 < 12 then 154
  else if delta rv k 2 < 10 then 154
  else if delta rv k 13 < 9 then 154 else high k

def bank (k : Nat) :=
  if 102 < delta rv k 64 then reserved k else 565

def product (k : Nat) :=
  if rv.mask k 240 ≠ 176 then bank k else 384

def route (k : Nat) :=
  if rv.signedKey 21 ≥ rv.signedKey k then
    if k = 0 then 390 else if k = 12 then 384 else product k
  else if delta rv k 22 < 2 then 390 else product k

def target (k : UInt8) :=
  if (ReleaseSliceFields.policyForm k).isSome then 390
  else if ReleaseProduct.handles k then 384
  else if 64 ≤ k.toNat ∧ k.toNat ≤ 166 then 565
  else if ReleaseControl.policyMarker k.toNat then 154 else 621

theorem route_eq (k : UInt8) : route k.toNat = target k :=
  (show ∀ i : Fin 256, route i.val = target (UInt8.ofFin i) by decide +kernel) k.toFin

abbrev extensionKind (k : UInt8) := k = 0x32

def classify (op : Alu) (w : Registers) (k : Nat) :=
  put (put w 14 k) 10 (op.plus 0 21)

def loaded (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 19) 0)) 13 (op.plus (w 18) 0)

def rangeRegs (op : Alu) (w : Registers) (lo width : Nat) :=
  put (put w 11 (delta op (w 14) lo)) 12 (op.plus 0 width)

structure Switch (code : List Insn) (start : Nat) : Prop where
  read : ∀ op w, runSegment code op 3 (start+248) w =
    .read 1 (op.plus (w 2) 16) fun k =>
      let t := classify op w k
      if op.signedKey (op.plus 0 21) ≥ op.signedKey k then .tail (address (start+376)) t
      else .tail (address (start+251)) t
  low : ∀ op w, runSegment code op 3 (start+376) w =
    let t := loaded op w
    if w 14 = 0 then .tail (address (start+390)) t else .tail (address (start+379)) t
  wide : ∀ op w, runSegment code op 2 (start+379) w =
    let t := put w 11 (op.plus 0 12)
    if w 14 = op.plus 0 12 then .tail (address (start+384)) t else .tail (address (start+381)) t
  program : ∀ op w, runSegment code op 5 (start+251) w =
    let t := loaded op (rangeRegs op w 22 2)
    if delta op (w 14) 22 < op.plus 0 2 then .tail (address (start+390)) t
    else .tail (address (start+256)) t
  extension : ∀ op w, runSegment code op 2 (start+256) w =
    let t := put w 11 (op.plus 0 50)
    if w 14 ≠ op.plus 0 50 then .tail (address (start+381)) t else .tail (address (start+258)) t
  product : ∀ op w, runSegment code op 3 (start+381) w =
    let t := put (put w 11 (op.mask (w 14) 240)) 12 (op.plus 0 176)
    if op.mask (w 14) 240 ≠ op.plus 0 176 then .tail (address (start+562)) t
    else .tail (address (start+384)) t
  bank : ∀ op w, runSegment code op 3 (start+562) w =
    let t := rangeRegs op w 64 102
    if op.plus 0 102 < delta op (w 14) 64 then .tail (address (start+606)) t
    else .tail (address (start+565)) t
  small : ∀ op w, runSegment code op 4 (start+606) w =
    let t := put (rangeRegs op w 24 12) 10 (op.plus 0 2)
    if delta op (w 14) 24 < op.plus 0 12 then .tail (address (start+154)) t
    else .tail (address (start+610)) t
  second : ∀ op w, runSegment code op 3 (start+610) w =
    let t := rangeRegs op w 2 10
    if delta op (w 14) 2 < op.plus 0 10 then .tail (address (start+154)) t
    else .tail (address (start+613)) t
  third : ∀ op w, runSegment code op 3 (start+613) w =
    let t := rangeRegs op w 13 9
    if delta op (w 14) 13 < op.plus 0 9 then .tail (address (start+154)) t
    else .tail (address (start+616)) t
  high : ∀ op w, runSegment code op 2 (start+616) w =
    let t := put w 11 (op.plus 0 43)
    if op.plus 0 43 < w 14 then .tail (address (start+154)) t else .tail (address (start+618)) t
  middle : ∀ op w, runSegment code op 3 (start+618) w =
    let t := rangeRegs op w 37 5
    if delta op (w 14) 37 < op.plus 0 5 then .tail (address (start+154)) t
    else .tail (address (start+621)) t

structure Live (domain : Nat → Prop) (v : Registers) (pc : Nat) (b k : UInt8)
    (w : Registers) (a : RAM) : Prop extends Frame domain v pc w a where
  dst : w 13 = lo b
  rd : w 9 = v 12
  kind : w 14 = k.toNat
  flag : w 8 = v 11
  machine : w 19 = v 10
  backup : w 18 = lo b

def At (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start : Nat) (b k : UInt8) (a : RAM) (off : Nat) :=
  ∃ cost t, Live domain v pc b k t a ∧
    (if off = 154 ∨ off = 621 then t 10 = 2 else t 10 = v 10) ∧
    Link.AtPC text domain s cost (start+off) t a

variable {domain : Nat → Prop} {v w : Registers} {pc p len start fuel : Nat}
  {s : Cpu} {text : List Nat} {a m : RAM} {b k : UInt8} {bs : List UInt8}

theorem Live.set (live : Live domain v pc b k w a) (i x : Nat)
    (reg : i = 10 ∨ i = 11 ∨ i = 12) : Live domain v pc b k (put w i x) a := by
  rcases reg with rfl | rfl | rfl <;>
    exact ⟨live.toFrame.write _ _ (by decide), live.dst, live.rd, live.kind, live.flag,
      live.machine, live.backup⟩

theorem Live.range (live : Live domain v pc b k w a) (lo width : Nat) :
    Live domain v pc b k (rangeRegs rv w lo width) a :=
  (live.set 11 _ (by decide)).set 12 _ (by decide)

end PackedPolicy

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
