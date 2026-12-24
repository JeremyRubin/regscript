import RegScript.RV.Transfer

/-! The packed batch dispatcher reads a one-byte routine ID. An ff
byte ends a batch only on a continuation. The count is fetched only
after this test, including for an initial ff. -/
namespace RegScript.RV64.BatchId

structure Site where
  start : Nat
  reader : Nat
  reject : Nat

def args (op : Alu) (r : Registers) :=
  put (put r 11 (op.plus (r 2) 31)) 10 (op.plus (r 8) 0)

def Site.linked (l : Site) (r : Registers) :=
  put (args rv r) 1 (address (l.start+4))

def tested (op : Alu) (r : Registers) (b : Nat) :=
  let t := put (put r 10 b) 10 (op.mask b 255)
  let t := put t 11 (op.plus (t 10) (2^64-255))
  let t := put t 11 (op.ltU (t 11) 1)
  let t := put t 11 (op.mask (t 20) (t 11))
  put t 18 (op.plus 0 1)

/-- Each field is checked on the actual linked instructions. The
site contains no register values or instruction immediates. -/
structure Layout (code : List Insn) (l : Site) : Prop where
  setup : ∀ op r, runSegment code op 4 l.start r =
    runSegment code op 2 (l.start+2) (args op r)
  target : Replay.callTarget code (l.start+2) = some (address l.reader)
  status : ∀ r, runSegment code rv 1 (l.start+4) r =
    if r 10 = 0 then .tail (address l.reject) r else .tail (address (l.start+5)) r
  test : ∀ op r, runSegment code op 7 (l.start+5) r =
    .read 1 (op.plus (r 2) 31) fun b =>
      let t := tested op r b
      if t 11 ≠ 0 then .tail (address (l.reject+1)) t else .tail (address (l.start+12)) t
  count : ∀ op r, runSegment code op 2 (l.start+12) r =
    .read 4 (op.plus (r 24) 1544) fun n =>
      let t := put r 11 (op.signed 32 n)
      if t 10 ≥ t 11 then .tail (address l.reject) t else .tail (address (l.start+14)) t
  fail : ∀ r, runSegment code rv 2 l.reject r =
    .tail (address (l.reject+2)) (put (put r 18 0) 10 0)
  stop : ∀ r, runSegment code rv 1 (l.reject+1) r =
    .tail (address (l.reject+2)) (put r 10 (rv.plus (r 18) 0))

theorem Layout.invoke {code : List Insn} {l : Site} (h : Layout code l) (r : Registers) :
    runSegment code rv 4 l.start r = .tail (address l.reader) (l.linked r) := by
  rw [h.setup, Replay.direct_call h.target]
  rfl

inductive Decision where
  | invalid
  | complete
  | routine (id : UInt8)
  deriving DecidableEq

def decideId (more : Bool) (count : Nat) (ok : Bool) (b : UInt8) : Decision :=
  if !ok then .invalid
  else if more && b == 255 then .complete
  else if b.toNat < count then .routine b
  else .invalid

theorem tested_id (r : Registers) (b : UInt8) :
    tested rv r b.toNat 10 = b.toNat :=
  Nat.and_two_pow_sub_one_of_lt_two_pow b.toNat_lt

set_option maxRecDepth 8192 in
theorem tested_stop (r : Registers) (b : UInt8) (more : Bool) (flag : r 20 &&& 1 = more.toNat) :
    tested rv r b.toNat 11 ≠ 0 ↔ (more && b == 255) = true := by
  have value (op : Alu) : tested op r b.toNat 11 =
      op.mask (r 20) (op.ltU (op.plus (op.mask b.toNat 255) (2^64-255)) 1) := rfl
  have bit (x y : Nat) : rv.mask (r 20) (rv.ltU x y) = rv.mask more.toNat (rv.ltU x y) := by
    change r 20 &&& sltu x y = more.toNat &&& sltu x y
    unfold sltu
    split
    · rw [← flag, Nat.and_assoc]
      rfl
    · simp
  rw [value, bit]
  exact (show ∀ m : Bool, ∀ i : Fin 256,
    (rv.mask m.toNat (rv.ltU (rv.plus (rv.mask (UInt8.ofFin i).toNat 255) (2^64-255)) 1) ≠ 0) ↔
      (m && UInt8.ofFin i == 255) = true by decide +kernel) more b.toFin

end RegScript.RV64.BatchId
