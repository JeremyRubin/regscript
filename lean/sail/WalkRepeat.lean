import WalkBranch

/-! A nonzero halfword distinguishes REPEAT from IF. The branch
tests the high 16 bits of the decremented count while the store
uses the low 16 bits. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def countRegs (op : Alu) (w : Registers) (loops : Nat) :=
  let wide := op.left (w 17) 48
  let neg := op.plus 0 (2^64-1)
  let t := put (put w 15 (op.signed 32 loops)) 16 wide
  let t := put (put t 5 neg) 5 (op.left neg 48)
  let t := put t 16 (op.plus wide (op.left neg 48))
  put t 17 (op.plus (w 17) (2^64-1))

structure CountCode (code : List Insn) (start : Nat) : Prop where
  count : ∀ op w, runSegment code op 8 (start+19) w =
    .read 4 (op.plus (w 12) 464) fun loops =>
      let t := countRegs op w loops
      .write 2 (op.plus (w 13) 34) (op.half (t 17)) <|
        if t 16 = 0 then .tail (address (start+132)) t else .tail (address (start+27)) t
  leave : ∀ op w, runSegment code op 3 (start+132) w =
    let n := op.addWord (w 15) (2^64-1)
    let t := put w 15 n
    .write 4 (op.plus (w 12) 464) (op.low n) <|
      if w 11 ≠ 0 then .tail (address (start+139)) t else .tail (address (start+135)) t
  outer : ∀ op w, runSegment code op 4 (start+135) w =
    let flag := op.ltU 0 (w 15)
    .write 1 (op.plus (w 10) 65) (op.byte flag) <|
    .read 1 (op.plus (w 13) 32) fun ordinal =>
      .write 1 (op.plus (w 10) 64) (op.byte ordinal) <|
      .tail (address (start+139)) (put (put w 11 flag) 11 ordinal)

variable {domain : Nat → Prop} {v w : Registers} {pc p len start n left j fuel : Nat}
  {m a : RAM} {s : Cpu} {text : List Nat}

theorem decrement (x : Nat) (fits : x < 65535) :
    rv.plus (x+1) (2^64-1) = x ∧
    rv.plus (rv.left (x+1) 48) (rv.left (rv.plus 0 (2^64-1)) 48) = x * 2^48 := by
  constructor
  · change (x+1+(2^64-1)) % 2^64 = x
    omega
  rw [show rv.left (rv.plus 0 (2^64-1)) 48 = 2^64-2^48 by decide]
  change (slli (x+1) 48+(2^64-2^48)) % 2^64 = _
  rw [slli, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show (x+1)*2^48 < 2^64 by omega),
    show (x+1)*2^48+(2^64-2^48) = x*2^48+2^64 by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem count_values (visits : w 17 = left+1) (fits : left < 65535) (small : j < 4) :
    let t := countRegs rv w (j+1)
    t 15 = j+1 ∧ t 16 = left*2^48 ∧ rv.half (t 17) = left := by
  have vals (op : Alu) :
      let t := countRegs op w (j+1)
      t 15 = op.signed 32 (j+1) ∧
      t 16 = op.plus (op.left (w 17) 48) (op.left (op.plus 0 (2^64-1)) 48) ∧
      t 17 = op.plus (w 17) (2^64-1) := ⟨rfl, rfl, rfl⟩
  have eq := vals rv
  dsimp only at eq ⊢
  rw [eq.1, eq.2.1, eq.2.2, visits, (decrement left fits).1, (decrement left fits).2]
  exact ⟨if_pos (show j+1 < 2^31 by omega), rfl, Nat.mod_eq_of_lt (show left < 65536 by omega)⟩

def counted (v : Registers) (n left : Nat) (m : RAM) :=
  storeLE (saved v m) 2 (v 12+12*n+34) left

theorem CountCode.step (code : CountCode (loadLinked text 0) start) (image : Link.Image text)
    (h : Caller domain v pc p len) (stack : Stack domain v) (small : n < 36)
    (hit : Link.AtPC text domain s fuel (start+19) w (saved v m))
    (ptr : w 12 = v 12) (addr : w 13 = v 12+12*n)
    (visits : w 17 = left+1) (fits : left < 65535) (bound : j < 4)
    (loops : readLE m 4 (v 12+464) = j+1) :
    Link.AtPC text domain s (fuel+8) (if left = 0 then start+132 else start+27)
      (countRegs rv w (j+1)) (counted v n left m) := by
  have := stack.room
  apply hit.then_segment image (by decide)
  rw [code.count, addr, ptr, show rv.plus (v 12) 464 = v 12+464 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 12+12*n) 34 = v 12+12*n+34 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (stack.field (by decide)) ((stack.read h (by decide)).trans loops) ?_
  have eq := count_values visits fits bound
  dsimp only at eq ⊢
  rw [eq.2.1, eq.2.2]
  simp only [show left*2^48 = 0 ↔ left = 0 by omega]
  refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

/-- Registers shared by the final visit and a loop back-edge. -/
structure Loop (v : Registers) (len n j : Nat) (w : Registers) : Prop where
  keep : Restores (opened v len len) w
  addr : w 13 = v 12+12*n
  mode : w 11 = v 11
  reader : w 12 = v 12
  index : w 14 = n
  loops : w 15 = j+1
  machine : w 10 = v 10

private theorem loop_at_count (w : Registers) (keep : Restores (opened v len len) w)
    (addr : w 13 = v 12+12*n) (mode : w 11 = v 11) (ptr : w 12 = v 12)
    (index : w 14 = n) (machine : w 10 = v 10)
    (visits : w 17 = left+1) (fits : left < 65535) (bound : j < 4) :
    Loop v len n j (countRegs rv w (j+1)) := by
  have saved (op : Alu) : Restores w (countRegs op w (j+1)) := by
    intro i _ quiet
    have ne : i ≠ 5 ∧ i ≠ 15 ∧ i ≠ 16 ∧ i ≠ 17 := by simp [volatile] at quiet; omega
    simp only [countRegs, put, ne, ↓reduceIte]
  have fields (op : Alu) :
      let t := countRegs op w (j+1)
      t 13 = w 13 ∧ t 11 = w 11 ∧ t 12 = w 12 ∧ t 14 = w 14 ∧ t 10 = w 10 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, b, c, d, e⟩ := fields rv
  exact ⟨fun i ne q => (saved rv i ne q).trans (keep i ne q), a.trans addr, b.trans mode,
    c.trans ptr, d.trans index, (count_values visits fits bound).1, e.trans machine⟩

theorem CountCode.enter (code : CountCode (loadLinked text 0) start)
    (ranges : Ranges text start) (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m [])
    (stack : Stack domain v) (small : n < 36) (depth : readLE m 4 (v 12+460) = n+1)
    (count : readLE m 2 (v 12+12*n+34) = left+1) (bound : j < 4)
    (loops : readLE m 4 (v 12+464) = j+1) :
    ∃ t, Loop v len n j t ∧
      Link.AtPC text domain s 27 (if left = 0 then start+132 else start+27)
        t (counted v n left m) := by
  have hit := ranges.locate.enter ranges.image ranges.push ranges.endCode entry ram h input
    stack small depth count
  rw [if_neg (Nat.succ_ne_zero _)] at hit
  let w := stacked v len n (left+1)
  have values := stacked_values v len (left+1) small stack.room
  have fits : left < 65535 := by
    have := read_fits m 2 (v 12+12*n+34)
    omega
  have next := code.step ranges.image h stack small hit rfl values.1 rfl fits bound loops
  exact ⟨_, loop_at_count w (stacked_kept v len n (left+1)) values.1 rfl rfl values.2
    rfl rfl fits bound, next⟩

theorem Stack.counted (stack : Stack domain v) (h : Caller domain v pc p len)
    (small : n < 36) : SameSpills v (WalkBatch.counted v n left m) m := by
  have savedOK : SameSpills v (saved v m) m := fun _ _ _ => rfl
  rw [WalkBatch.counted, Nat.add_assoc]
  exact savedOK.write stack h (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
