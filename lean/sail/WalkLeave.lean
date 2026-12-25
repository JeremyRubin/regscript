import WalkRepeat

/-! The last REPEAT visit decrements the loop depth. Execution
also restores the enclosing ordinal and in-loop flag. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Ordinals (v : Registers) : Prop where
  room : v 10+74 ≤ 2^64
  stack : v 10+74 ≤ base v ∨ v 2 ≤ v 10+72
  state : v 10+74 ≤ v 12 ∨ v 12+472 ≤ v 10+72

def unloop (v : Registers) (n j : Nat) (m : RAM) :=
  storeLE (counted v n 0 m) 4 (v 12+464) j

def outerState (v : Registers) (j ordinal : Nat) (a : RAM) :=
  storeLE (storeLE a 1 (v 10+73) (if j = 0 then 0 else 1)) 1 (v 10+72) ordinal

variable {domain : Nat → Prop} {v w : Registers} {pc p len start n j pos parent ordinal fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat}

theorem SameSpills.machine {offset k value : Nat} (same : SameSpills v a m)
    (h : Caller domain v pc p len) (machine : Ordinals v)
    (lo : 72 ≤ offset) (hi : offset+k ≤ 74) :
    SameSpills v (storeLE a k (v 10+offset) value) m := by
  intro i low high
  have := machine.stack
  have := h.top
  exact (store_outside _ _ _ _ _ (by omega)).trans (same i low high)

theorem Range.unloop (fields : Range v n parent pos m) (stack : Stack domain v)
    (h : Caller domain v pc p len) (small : n < 36) :
    Range v n parent pos (WalkBatch.unloop v n j m) := by
  have initial := fields.saved stack h small
  unfold WalkBatch.unloop counted
  constructor
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact initial.size
  rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
  exact initial.resume

theorem Range.outer (fields : Range v n parent pos a) (machine : Ordinals v)
    (small : n < 36) : Range v n parent pos (outerState v j ordinal a) := by
  have := machine.state
  unfold outerState
  constructor
  · rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
    exact fields.size
  rw [read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
  exact fields.resume

theorem unloop_ordinal (stack : Stack domain v) (h : Caller domain v pc p len)
    (small : n < 36) (outer : readLE m 1 (v 12+12*n+32) = ordinal) :
    readLE (unloop v n j m) 1 (v 12+12*n+32) = ordinal := by
  rw [unloop, counted, read_disjoint _ _ _ _ _ _ (by omega), read_disjoint _ _ _ _ _ _ (by omega)]
  rw [Nat.add_assoc] at outer ⊢
  exact (stack.read h (by omega)).trans outer

private theorem lower_loops (small : j < 4) :
    rv.addWord (j+1) (2^64-1) = j ∧ rv.low j = j := by
  exact (show ∀ k : Fin 4, rv.addWord (k.val+1) (2^64-1) = k.val ∧ rv.low k.val = k.val by
    decide +kernel) ⟨j, small⟩

theorem CountCode.exit (code : CountCode (loadLinked text 0) start) (image : Link.Image text)
    (stack : Stack domain v) (bound : j < 4) (regs : Loop v len n j w)
    (hit : Link.AtPC text domain s fuel (start+148) w (counted v n 0 m)) :
    Link.AtPC text domain s (fuel+3) (if v 11 ≠ 0 then start+155 else start+151)
      (put w 15 j) (unloop v n j m) := by
  apply hit.then_segment image (by decide)
  rw [code.leave, regs.loops, regs.reader, regs.mode, (lower_loops bound).1,
    show rv.plus (v 12) 464 = v 12+464 from Nat.mod_eq_of_lt (by have := stack.room; omega)]
  refine Link.Reaches.store (lower_loops bound).2 ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem CountCode.reset (code : CountCode (loadLinked text 0) start) (image : Link.Image text)
    (stack : Stack domain v) (machine : Ordinals v) (small : n < 36)
    (hit : Link.AtPC text domain s fuel (start+151) w a)
    (addr : w 10 = v 12+12*n) (loops : w 15 = j) (arg : w 18 = v 10)
    (outer : readLE a 1 (v 12+12*n+32) = ordinal) :
    let t := put (put w 11 (rv.ltU 0 j)) 11 ordinal
    Link.AtPC text domain s (fuel+4) (start+155) t (outerState v j ordinal a) := by
  have := machine.room
  have := stack.room
  have flag : rv.byte (rv.ltU 0 j) = if j = 0 then 0 else 1 := by
    change (if 0 < j then 1 else 0) % 256 = _
    split <;> split <;> first | rfl | omega
  have fits : ordinal < 256 := outer ▸ read_fits a 1 (v 12+12*n+32)
  have byte : rv.byte ordinal = ordinal := Nat.mod_eq_of_lt fits
  dsimp only
  apply hit.then_segment image (by decide)
  rw [code.outer, addr, loops, arg]
  dsimp only
  rw [flag,
    show rv.plus (v 10) 73 = v 10+73 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 32 = v 12+12*n+32 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store rfl ?_
  have := machine.state
  refine Link.Reaches.load (fun i lo hi => stack.mapped i (by omega) (by omega))
    ((read_disjoint _ _ _ _ _ _ (by omega)).trans outer) ?_
  exact Link.Reaches.store byte (Link.Reaches.tail _ _ _ _)

def afterLast (v : Registers) (n j parent pos ordinal : Nat) (m : RAM) :=
  let a := unloop v n j m
  restoreRange v n parent pos (if v 11 ≠ 0 then a else outerState v j ordinal a)

theorem CountCode.last (code : CountCode (loadLinked text 0) start) (ranges : Ranges text start)
    (h : Caller domain v pc p len) (stack : Stack domain v) (small : n < 36)
    (bound : j < 4) (regs : Loop v len n j w)
    (hit : Link.AtPC text domain s fuel (start+148) w (counted v n 0 m))
    (fields : Range v n parent pos m)
    (execute : v 11 = 0 → Ordinals v ∧ readLE m 1 (v 12+12*n+32) = ordinal) :
    More text domain s v pc (afterLast v n j parent pos ordinal m) := by
  have next := code.exit ranges.image stack bound regs hit
  have same : SameSpills v (unloop v n j m) m :=
    (stack.counted h small).write stack h (by decide)
  have keep : Restores (opened v len len) (put w 15 j) := by
    intro i ne q
    rw [put, if_neg (show i ≠ 15 by rintro rfl; contradiction)]
    exact regs.keep i ne q
  dsimp only [afterLast]
  by_cases scan : v 11 ≠ 0
  · rw [if_pos scan] at next ⊢
    exact ⟨_, ranges.resume.restore ranges.image ranges.pop h next keep same stack small
      (fields.unloop stack h small) regs.reader regs.addr regs.index⟩
  rw [if_neg scan] at next ⊢
  obtain ⟨machine, outer⟩ := execute (by omega)
  have done := code.reset ranges.image stack machine small next regs.addr (j := j) rfl
    regs.machine (unloop_ordinal stack h small outer)
  dsimp only at done
  have stable : SameSpills v (outerState v j ordinal (unloop v n j m)) m :=
    (same.machine h machine (by decide) (by decide)).machine h machine (by decide) (by decide)
  refine ⟨_, ranges.resume.restore ranges.image ranges.pop h done ?_ stable stack small
    ((fields.unloop stack h small).outer machine small) regs.reader regs.addr regs.index⟩
  intro i ne q
  have notArg : i ≠ 11 := by rintro rfl; contradiction
  rw [put, if_neg notArg, put, if_neg notArg]
  exact keep i ne q

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
