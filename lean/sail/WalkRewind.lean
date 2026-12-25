import WalkLeave

/-! The second and later REPEAT visits advance a byte ordinal
and rewind the reader using an unsigned 32-bit subtraction. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def extendWord (op : Alu) (x : Nat) := op.right (op.left x 32) 32

def ordinalSlot (op : Alu) (w : Registers) :=
  let n := op.plus (w 15) (2^64-1)
  let t := put (put w 15 n) 15 (op.left n 32)
  let delta := extendWord op n
  put (put t 15 delta) 15 (op.plus (w 12) delta)

def rewound (op : Alu) (w : Registers) (pos width : Nat) :=
  let t := put (put w 11 (op.signed 32 pos)) 10 width
  let n := op.subWord (op.signed 32 pos) width
  put (put (put t 11 n) 11 (op.left n 32)) 11 (extendWord op n)

structure Revisit (code : List Insn) (start : Nat) : Prop where
  increment : ∀ op w, runSegment code op 8 (start+28) w =
    let t := ordinalSlot op w
    .read 1 (op.plus (t 15) 456) fun ord =>
      let next := op.plus ord 1
      .write 1 (op.plus (t 15) 456) (op.byte next) <|
      .write 1 (op.plus (w 18) 72) (op.byte next) <|
      .tail (address (start+36)) (put (put t 11 ord) 11 next)
  rewind : ∀ op w, runSegment code op 7 (start+36) w =
    .read 4 (op.plus (w 10) 28) fun pos =>
    .read 1 (op.plus (w 10) 33) fun width =>
      let t := rewound op w pos width
      .write 8 (op.plus (w 12) 16) (t 11) <|
      .tail (address (start+160)) t

variable {domain : Nat → Prop} {v w : Registers} {pc p len start n j left fuel pos width : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat} {ord : UInt8}

theorem truncate (x : Nat) : extendWord rv x = x % 2^32 := by
  change (slli x 32) >>> 32 = _
  rw [slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    show (2:Nat)^64 = 2^32 * 2^32 by decide, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (by decide)]

theorem rewind_word (room : pos < 2^32) (fits : width ≤ pos) :
    extendWord rv (rv.subWord (rv.signed 32 pos) width) = pos-width := by
  rw [truncate]
  change sx 32 ((sx 32 pos + 2^64 - width) % 2^32) % 2^32 = _
  have low : (sx 32 pos + 2^64 - width) % 2^32 = pos-width := by
    unfold sx
    split <;> omega
  rw [low]
  unfold sx
  split <;> omega

theorem slot_value (loops : w 15 = j+1) (bound : j < 4) (room : w 12+472 ≤ 2^64) :
    ordinalSlot rv w 15 = w 12+j := by
  have eq (op : Alu) :
      ordinalSlot op w 15 = op.plus (w 12) (extendWord op (op.plus (w 15) (2^64-1))) := rfl
  rw [eq, loops, (decrement j (by omega)).1, truncate, Nat.mod_eq_of_lt (show j < 2^32 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

def advanced (v : Registers) (j : Nat) (ord : UInt8) (a : RAM) :=
  let next := (ord + 1).toNat
  storeLE (storeLE a 1 (v 12+j+456) next) 1 (v 10+72) next

theorem Revisit.advance (code : Revisit (loadLinked text 0) start) (image : Link.Image text)
    (stack : Stack domain v) (machine : Ordinals v) (bound : j < 4)
    (hit : Link.AtPC text domain s fuel (start+28) w a)
    (regs : Loop v len n j w) (slot : readLE a 1 (v 12+j+456) = ord.toNat) :
    ∃ t, Restores (opened v len len) t ∧ t 10 = v 12+12*n ∧ t 12 = v 12 ∧
      Link.AtPC text domain s (fuel+8) (start+36) t (advanced v j ord a) := by
  have := stack.room
  have := machine.room
  have ix : ordinalSlot rv w 15 = v 12+j := by
    rw [slot_value regs.loops bound (by rw [regs.reader]; omega), regs.reader]
  let t := put (put (ordinalSlot rv w) 11 ord.toNat) 11 (rv.plus ord.toNat 1)
  have stable (op : Alu) (x y : Nat) (i : Nat) (a : i ≠ 11) (b : i ≠ 15) :
      put (put (ordinalSlot op w) 11 x) 11 y i = w i := by
    simp only [ordinalSlot, put, a, b, ↓reduceIte]
  refine ⟨t, ?_, (stable rv _ _ 10 (by decide) (by decide)).trans regs.addr,
    (stable rv _ _ 12 (by decide) (by decide)).trans regs.reader, ?_⟩
  · intro i other quiet
    have ne : i ≠ 11 ∧ i ≠ 15 := by simp [volatile] at quiet; omega
    exact (stable rv _ _ i ne.1 ne.2).trans (regs.keep i other quiet)
  have byte : rv.byte (rv.plus ord.toNat 1) = (ord+1).toNat := by
    rw [UInt8.toNat_add]
    change (ord.toNat+1) % 2^64 % 256 = (ord.toNat+1) % 256
    rw [Nat.mod_eq_of_lt (show ord.toNat+1 < 2^64 by have := ord.toNat_lt; omega)]
  apply hit.then_segment image (by decide)
  rw [code.increment]
  dsimp only
  rw [ix, regs.machine, show rv.plus (v 12+j) 456 = v 12+j+456 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega)) slot ?_
  exact Link.Reaches.store byte (Link.Reaches.store byte (Link.Reaches.tail _ _ _ _))

theorem Revisit.back (code : Revisit (loadLinked text 0) start) (ranges : Ranges text start)
    (h : Caller domain v pc p len) (stack : Stack domain v) (small : n < 36)
    (hit : Link.AtPC text domain s fuel (start+36) w a)
    (keep : Restores (opened v len len) w) (same : SameSpills v a m)
    (addr : w 10 = v 12+12*n) (ptr : w 12 = v 12)
    (endPos : readLE a 4 (v 12+12*n+28) = pos)
    (size : readLE a 1 (v 12+12*n+33) = width) (fits : width ≤ pos) :
    More text domain s v pc (storeLE a 8 (v 12+16) (pos-width)) := by
  have := stack.room
  have narrow : pos < 2^32 := endPos ▸ read_fits a 4 (v 12+12*n+28)
  have value (op : Alu) :
      rewound op w pos width 11 = extendWord op (op.subWord (op.signed 32 pos) width) := rfl
  have go : Link.AtPC text domain s (fuel+7) (start+160) (rewound rv w pos width)
      (storeLE a 8 (v 12+16) (pos-width)) := by
    apply hit.then_segment ranges.image (by decide)
    rw [code.rewind, addr, ptr,
      show rv.plus (v 12+12*n) 28 = v 12+12*n+28 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12+12*n) 33 = v 12+12*n+33 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 12) 16 = v 12+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega)) endPos ?_
    refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega)) size ?_
    exact Link.Reaches.store ((value rv).trans (rewind_word narrow fits))
      (Link.Reaches.tail _ _ _ _)
  refine ⟨_, ranges.resume.finish ranges.image ranges.pop h go ?_ (same.write stack h (by decide))⟩
  intro i ne quiet
  have temp : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
  simp only [rewound, put, temp, ↓reduceIte, keep i ne quiet]

def afterAgain (v : Registers) (n left j pos width : Nat) (ord : UInt8) (m : RAM) :=
  storeLE (advanced v j ord (counted v n left m)) 8 (v 12+16) (pos-width)

theorem Revisit.again (code : Revisit (loadLinked text 0) start) (ranges : Ranges text start)
    (h : Caller domain v pc p len) (stack : Stack domain v) (machine : Ordinals v)
    (small : n < 36) (bound : j < 4) (regs : Loop v len n j w)
    (hit : Link.AtPC text domain s fuel (start+28) w (counted v n left m))
    (slot : readLE m 1 (v 12+j+456) = ord.toNat)
    (endPos : readLE m 4 (v 12+12*n+28) = pos)
    (size : readLE m 1 (v 12+12*n+33) = width) (fits : width ≤ pos) :
    More text domain s v pc (afterAgain v n left j pos width ord m) := by
  have initial : readLE (counted v n left m) 1 (v 12+j+456) = ord.toNat := by
    rw [counted, read_disjoint _ _ _ _ _ _ (by omega)]
    rw [Nat.add_assoc] at slot ⊢
    exact (stack.read h (by omega)).trans slot
  obtain ⟨t, kept, addr, ptr, next⟩ := code.advance ranges.image stack machine bound hit regs initial
  have same : SameSpills v (advanced v j ord (counted v n left m)) m := by
    unfold advanced
    rw [show v 12+j+456 = v 12+(j+456) from Nat.add_assoc ..]
    exact ((stack.counted h small).write stack h (by omega)).machine h machine (by decide) (by decide)
  have := machine.state
  refine code.back ranges h stack small next kept same addr ptr ?_ ?_ fits
  · dsimp only [advanced, counted]
    rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
      read_disjoint _ _ _ _ _ _ (by omega)]
    rw [Nat.add_assoc] at endPos ⊢
    exact (stack.read h (by omega)).trans endPos
  dsimp only [advanced, counted]
  rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega),
    read_disjoint _ _ _ _ _ _ (by omega)]
  rw [Nat.add_assoc] at size ⊢
  exact (stack.read h (by omega)).trans size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
