import WalkHashFrame
import WalkHelper

/-! The hash field helper writes width and count into separate
  caller slots. Only the count is reloaded by preflight. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Hash

def layout : Helper :=
  ⟨48, 16, [(1,40), (8,32), (9,24), (18,16)], by decide, by decide, by decide,
    by decide, by decide, by decide⟩

def args (op : Alu) (w : Registers) :=
  let ptr := op.plus (w 12) 0
  let t := put (put w 11 (op.plus (w 2) 56)) 10 ptr
  put (put t 12 (op.plus (w 2) 40)) 8 (op.plus ptr 0)

def first (op : Alu) (w : Registers) :=
  let t := put (put w 8 (op.plus (w 12) 0)) 18 (op.plus (w 11) 0)
  put (put t 9 (op.plus (w 10) 0)) 11 (op.plus (w 2) 15)

def unpack (op : Alu) (w : Registers) (n : Nat) :=
  let t := put (put w 10 n) 11 (op.mask n 31)
  put (put t 10 (op.right n 5)) 11 (op.plus (op.mask n 31) 1)

def second (op : Alu) (w : Registers) :=
  put (put w 10 (op.plus (w 9) 0)) 11 (op.plus (w 8) 0)

def minimal (op : Alu) (n : Nat) :=
  op.ltU (op.plus n (2^64-8)) (2^64-7)

structure Code (code : List Insn) (start site byte : Nat) : Prop where
  args : ∀ op w, runSegment code op 6 (start+155) w =
    runSegment code op 2 (start+159) (Hash.args op w)
  call : Replay.callTarget code (start+159) = some (address site)
  back : ∀ w, runSegment code rv 1 (start+161) w =
    if w 10 = 0 then .tail (address (start+437)) w else .tail (address (start+162)) w
  count : ∀ op w, runSegment code op 3 (start+162) w =
    .read 1 (op.plus (w 2) 40) fun n =>
      .tail (address (start+434)) (put (put w 11 n) 10 (op.plus (w 8) 0))
  push : layout.prologue code site
  first : ∀ op w, runSegment code op 6 (site+5) w =
    runSegment code op 2 (site+9) (Hash.first op w)
  field : Replay.callTarget code (site+9) = some (address byte)
  test : ∀ w, runSegment code rv 1 (site+11) w =
    if w 10 = 0 then .tail (address (site+29)) w else .tail (address (site+12)) w
  unpack : ∀ op w, runSegment code op 7 (site+12) w =
    .read 1 (op.plus (w 2) 15) fun n =>
      let t := Hash.unpack op w n
      .write 1 (op.plus (w 18) 0) (op.byte (t 11)) <|
      .write 1 (op.plus (w 8) 0) (op.byte (t 10)) <|
      if t 10 = 0 then .tail (address (site+21)) t else .tail (address (site+19)) t
  inline_ : ∀ op w, runSegment code op 2 (site+19) w =
    .tail (address (site+29)) (put w 10 (op.plus 0 1))
  second : ∀ op w, runSegment code op 4 (site+21) w =
    runSegment code op 2 (site+23) (Hash.second op w)
  extra : Replay.callTarget code (site+23) = some (address byte)
  ok : ∀ w, runSegment code rv 1 (site+25) w =
    if w 10 = 0 then .tail (address (site+29)) w else .tail (address (site+26)) w
  check : ∀ op w, runSegment code op 3 (site+26) w =
    .read 1 (op.plus (w 8) 0) fun n =>
      let t := put (put w 10 n) 10 (op.plus n (2^64-8))
      .tail (address (site+29)) (put t 10 (minimal op n))
  pop : Link.Epilogue code (site+29) layout.size layout.regs

structure Reader (text : List Nat) (start site byte take : Nat) : Prop where
  code : Code (loadLinked text 0) start site byte
  leaf : Link.Leaf text byte rsByteBytes
  tail : TailTake text start take

variable {domain : Nat → Prop} {v u w : Registers} {pc p len start site byte take fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {bs : List UInt8} {b tag : UInt8}

theorem Reader.reject (r : Reader text start site byte take) (h : Caller domain v pc p len)
    (hit : Link.AtPC text domain s fuel (site+29) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+161))
    (zero : w 10 = 0) : OperandStep text domain s v pc p len m none := by
  obtain ⟨_, t, _, frame, eq, back⟩ := n.finish h r.leaf.toImage r.code.pop hit link
  have test := r.code.back t
  have fail := eq.trans zero
  rw [if_pos fail] at test
  have out := r.tail.exit_.packed (back.then_tail r.leaf.toImage (by decide) test) frame
  rw [fail] at out
  exact ⟨_, n.same, out⟩

theorem Reader.accept {k : Nat} (r : Reader text start site byte take)
    (h : Caller domain v pc p len) (hit : Link.AtPC text domain s fuel (site+29) w a)
    (n : Nested layout domain v pc u m w a) (link : u 1 = address (start+161))
    (rd : u 8 = v 12) (one : w 10 = 1) (input : OperandReader (v 12) p len a bs)
    (count : readLE a 1 (base v+40) = k) :
    OperandStep text domain s v pc p len m (Wire.fixed k bs) := by
  obtain ⟨fuel', t, abi, frame, eq, back⟩ := n.finish h r.leaf.toImage r.code.pop hit link
  have test := r.code.back t
  rw [if_neg (by omega)] at test
  have load := back.then_tail r.leaf.toImage (by decide) test
  have := h.top
  have := h.fits 2
  have := h.room
  have next : Link.AtPC text domain s (fuel'+1+3) (start+434)
      (put (put t 11 k) 10 (v 12)) a := by
    apply load.then_segment r.leaf.toImage (k := 3) (by decide)
    rw [r.code.count, frame.sp,
      show rv.plus (base v) 40 = base v+40 from Nat.mod_eq_of_lt (by omega),
      (abi 8 rfl).trans rd, show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (h.fits 12)]
    exact Link.Reaches.load (fun i lo hi => h.stack i (by omega) (by omega)) count
      (Link.Reaches.tail _ _ _ _)
  exact r.tail.run next ((frame.write 11 k (by decide)).write 10 (v 12) (by decide))
    h input n.same rfl rfl

end Hash

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
