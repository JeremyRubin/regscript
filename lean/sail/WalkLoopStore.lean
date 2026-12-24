import WalkLoopPush

/-! Execute the five slot stores and the execution-only ordinal reset. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def saveLoop (v : Registers) (len n : Nat) (x : Prefix) (ord : UInt8) (m : RAM) :=
  let a := v 12+12*n
  let m := storeLE (storeLE m 4 (a+24) len) 4 (a+28) (x.stop len)
  let m := storeLE (storeLE m 1 (a+32) ord.toNat) 1 (a+33) x.width.toNat
  storeLE m 2 (a+34) (x.visits v)

def startOrdinal (v : Registers) (j : Nat) (m : RAM) :=
  storeLE (storeLE m 1 (v 12+j+456) 0) 2 (v 10+72) 256

def activateLoop (v : Registers) (j : Nat) (m : RAM) :=
  if v 11 ≠ 0 then m else startOrdinal v j m

variable {domain : Nat → Prop} {v w : Registers} {pc p len start n j fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {x : Prefix} {ord : UInt8}

theorem PushLoop.store (code : PushLoop (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+497) w m)
    (regs : PushRegs v len n x ord w) (stack : Stack domain v)
    (small : n < 36) (fits : len < 2^32) (stop : x.stop len ≤ len)
    (count : readLE m 4 (v 12+464) = j) :
    Link.AtPC text domain s (fuel+7) (if v 11 ≠ 0 then start+508 else start+504)
      (put w 5 j) (saveLoop v len n x ord m) := by
  have := stack.room
  have := x.visits_bound v
  apply hit.then_segment image (k := 7) (by decide)
  rw [code.save, regs.rd, show rv.plus (v 12) 464 = v 12+464 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) count ?_
  rw [regs.slot, regs.limit, regs.stop, regs.outer, regs.width, regs.visits, regs.mode,
    show rv.plus (v 12+12*n) 24 = v 12+12*n+24 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 28 = v 12+12*n+28 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 32 = v 12+12*n+32 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 33 = v 12+12*n+33 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 34 = v 12+12*n+34 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.store (show rv.low len = len from Nat.mod_eq_of_lt fits) ?_
  refine Link.Reaches.store (show rv.low (x.stop len) = x.stop len from Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt stop fits)) ?_
  refine Link.Reaches.store (show rv.byte ord.toNat = ord.toNat from Nat.mod_eq_of_lt ord.toNat_lt) ?_
  refine Link.Reaches.store (show rv.byte x.width.toNat = x.width.toNat from
    Nat.mod_eq_of_lt x.width.toNat_lt) ?_
  refine Link.Reaches.store (show rv.half (x.visits v) = x.visits v from
    Nat.mod_eq_of_lt (show x.visits v < 65536 by omega)) ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem PushLoop.activate (code : PushLoop (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (if v 11 ≠ 0 then start+508 else start+504)
      (put w 5 j) m)
    (regs : PushRegs v len n x ord w) (stack : Stack domain v)
    (limited : j < 4) (room : v 10+74 ≤ 2^64) :
    ∃ cost t, Restores w t ∧ t 11 = v 12 ∧ t 13 = x.stop len ∧
      Link.AtPC text domain s cost (start+508) t (activateLoop v j m) := by
  unfold activateLoop
  split
  · rename_i scan
    rw [if_pos scan] at hit
    refine ⟨fuel, put w 5 j, ?_, regs.rd, regs.stop, hit⟩
    intro i _ quiet
    exact if_neg (by rintro rfl; contradiction)
  rename_i exec
  rw [if_neg exec] at hit
  let t := put (put (put w 5 j) 5 (rv.plus (v 12) j)) 10 (rv.plus 0 256)
  have keep : Restores w t := by
    intro i _ quiet
    have ne : i ≠ 5 ∧ i ≠ 10 := by simp [volatile] at quiet; omega
    simp only [t, put, ne, ↓reduceIte]
  refine ⟨fuel+4, t, keep, regs.rd, regs.stop, ?_⟩
  have := stack.room
  apply hit.then_segment image (by decide)
  rw [code.ordinal]
  have fields (op : Alu) :
      let z := put (put (put w 5 j) 5 (op.plus (v 12) j)) 10 (op.plus 0 256)
      z 5 = op.plus (v 12) j ∧ z 10 = op.plus 0 256 := ⟨rfl, rfl⟩
  have idx : put w 5 j 5 = j := rfl
  dsimp only
  rw [show put w 5 j 11 = v 12 from regs.rd, idx, show put w 5 j 8 = v 10 from regs.machine,
    (fields rv).1, (fields rv).2,
    show rv.plus (rv.plus (v 12) j) 456 = v 12+j+456 from
      (by rw [show rv.plus (v 12) j = v 12+j from Nat.mod_eq_of_lt (by omega)]
          exact Nat.mod_eq_of_lt (by omega)),
    show rv.plus (v 10) 72 = v 10+72 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))

theorem saveLoop.outside (i : Nat) (away : i < v 12+12*n+24 ∨ v 12+12*n+36 ≤ i) :
    saveLoop v len n x ord m i = m i := by
  dsimp only [saveLoop]
  repeat rw [store_outside _ _ _ _ _ (by omega)]

theorem activateLoop.outside (i : Nat) (away : i ≠ v 12+j+456)
    (machine : i < v 10+72 ∨ v 10+74 ≤ i) : activateLoop v j m i = m i := by
  unfold activateLoop
  split
  · rfl
  rw [startOrdinal, store_outside _ _ _ _ _ machine, store_outside _ _ _ _ _ (by omega)]

theorem reloadDepths (machine : Ordinals v) (small : n < 36) (limited : j < 4)
    (depth : readLE m 4 (v 12+460) = n) (count : readLE m 4 (v 12+464) = j) :
    let a := activateLoop v j (saveLoop v len n x ord m)
    readLE a 4 (v 12+460) = n ∧ readLE a 4 (v 12+464) = j := by
  have := machine.state
  have same (i : Nat) (lo : v 12+460 ≤ i) (hi : i < v 12+468) :
      activateLoop v j (saveLoop v len n x ord m) i = m i := by
    rw [activateLoop.outside i (by omega) (by omega), saveLoop.outside i (by omega)]
  exact ⟨(read_same _ _ (fun i lo hi => same i lo (by omega))).trans depth,
    (read_same _ _ (fun i lo hi => same i (by omega) (by omega))).trans count⟩

def narrow (v : Registers) (n j stop : Nat) (m : RAM) :=
  let m := storeLE m 8 (v 12+8) stop
  storeLE (storeLE m 4 (v 12+460) (n+1)) 4 (v 12+464) (j+1)

theorem narrow.outside {stop : Nat} (i : Nat) (cursor : i < v 12+8 ∨ v 12+16 ≤ i)
    (counts : i < v 12+460 ∨ v 12+468 ≤ i) : narrow v n j stop m i = m i := by
  dsimp only [narrow]
  repeat rw [store_outside _ _ _ _ _ (by omega)]

private theorem inc32 (i : Nat) (small : i < 36) :
    rv.low (rv.plus (rv.signed 32 i) 1) = i+1 :=
  (show ∀ k : Fin 36, rv.low (rv.plus (rv.signed 32 k.val) 1) = k.val+1 by
    decide +kernel) ⟨i, small⟩

theorem PushLoop.deepen {stop : Nat}
    (code : PushLoop (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+508) w m)
    (rd : w 11 = v 12) (end_ : w 13 = stop) (fits : stop < 2^32)
    (stack : Stack domain v) (small : n < 36) (limited : j < 4)
    (depth : readLE m 4 (v 12+460) = n) (count : readLE m 4 (v 12+464) = j) :
    Link.AtPC text domain s (fuel+10) (start+160) (deeper rv w n j) (narrow v n j stop m) := by
  have := stack.room
  apply hit.then_segment image (by decide)
  rw [code.depths, rd,
    show rv.plus (v 12) 460 = v 12+460 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 464 = v 12+464 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12) 8 = v 12+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) depth ?_
  refine Link.Reaches.load (stack.field (by decide)) count ?_
  have fields (op : Alu) :
      deeper op w n j 13 = extendWord op (w 13) ∧
      deeper op w n j 10 = op.plus (op.signed 32 n) 1 ∧
      deeper op w n j 12 = op.plus (op.signed 32 j) 1 := ⟨rfl, rfl, rfl⟩
  dsimp only
  rw [(fields rv).1, (fields rv).2.1, (fields rv).2.2, end_, truncate,
    Nat.mod_eq_of_lt fits, inc32 n small, inc32 j (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.store rfl
    (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)))

theorem deeper_kept (w : Registers) (n j : Nat) : Restores w (deeper rv w n j) := by
  intro i _ quiet
  have ne : i ≠ 10 ∧ i ≠ 12 ∧ i ≠ 13 := by simp [volatile] at quiet; omega
  simp only [deeper, put, ne, ↓reduceIte]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
