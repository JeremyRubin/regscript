import ZstdTableEntry

/-! A run-length table consumes exactly one byte. Test the remaining
  length first. Only a nonempty Input needs a readable pointer field. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def taken (w : Registers) (m : RAM) (src n : Nat) :=
  storeLE (storeLE m 8 (w 11) (src+1)) 8 (w 11+8) (n-1)

structure Cursor (domain : Nat → Prop) (w : Registers) (m : RAM) (src n : Nat) : Prop where
  index : w 13 < 3
  mode : w 14 = 1
  fits : w 11+16 ≤ 2^64
  input : Mapped domain 16 (w 11)
  ptr : readLE m 8 (w 11) = src
  len : readLE m 8 (w 11+8) = n

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start build fuel pc src n : Nat}

theorem Code.remainingInput (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (h : Cursor domain w m src n) :
    Link.AtPC text domain s (fuel+8) (if n = 0 then start+70 else start+48)
      (put (enter rv w) 13 n) m := by
  have := h.mode
  have step := code.lower image hit (by omega)
  rw [if_pos (by omega)] at step
  have := h.fits
  apply step.then_segment image (k := 2) (by decide)
  rw [code.remaining, show enter rv w 11 = w 11 from rfl,
    show rv.plus (w 11) 8 = w 11+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => h.input i (by omega) (by omega)) h.len ?_
  split <;> exact Link.Reaches.tail _ _ _ _

theorem Code.missingSymbol (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (h : Cursor domain w m src 0)
    (link : w 1 = address pc) :
    ∃ r, Preserved w r ∧ r 10 = 0 ∧ Link.AtPC text domain s (fuel+10) pc r m := by
  have empty := code.remainingInput image hit h
  rw [if_pos rfl] at empty
  exact code.reject image empty link ((enter.keep _).trans (Preserved.put_reg _ _ _ rfl))

def symbolRegs (w : Registers) (src n : Nat) := advance rv (put (enter rv w) 13 n) src

theorem symbolRegs.keep (w : Registers) (src n : Nat) : Preserved w (symbolRegs w src n) := by
  intro i q
  have away : i ≠ 10 ∧ i ≠ 13 ∧ i ≠ 14 := by simp [volatile] at q; omega
  simp only [symbolRegs, advance, put, away, ↓reduceIte]
  exact enter.keep w i q

private theorem values (op : Alu) (t : Registers) (src : Nat) :
    advance op t src 14 = op.plus src 1 ∧ advance op t src 13 = op.plus (t 13) (2^64-1) :=
  ⟨rfl,rfl⟩

theorem Code.takeSymbol (code : Code (loadLinked text 0) start build) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel start w m) (h : Cursor domain w m src n)
    (pos : n ≠ 0) (data : src ≠ 0) (bound : src+1 < 2^64) :
    Link.AtPC text domain s (fuel+14) (start+54) (symbolRegs w src n) (taken w m src n) := by
  have next := code.remainingInput image hit h
  rw [if_neg pos] at next
  have := h.fits
  have len : n < 2^64 := h.len ▸ read_fits m 8 (w 11+8)
  let t := put (enter rv w) 13 n
  have ptr : t 11 = w 11 := rfl
  have lo : advance rv t src 14 = src+1 :=
    (values rv t src).1.trans (Nat.mod_eq_of_lt bound)
  have hi : advance rv t src 13 = n-1 := by
    rw [(values rv t src).2, show t 13 = n from rfl]
    simp only [rv, add]
    omega
  apply next.then_segment image (k := 6) (by decide)
  rw [code.take, show put (enter rv w) 13 n 11 = w 11 from ptr,
    show rv.plus (w 11) 0 = w 11 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 11) 8 = w 11+8 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i l r => h.input i l (by omega)) h.ptr ?_
  dsimp only
  rw [if_neg data]
  exact Link.Reaches.store lo (Link.Reaches.store hi (Link.Reaches.tail _ _ _ _))

theorem taken.keep {i : Nat} (away : i < w 11 ∨ w 11+16 ≤ i) :
    taken w m src n i = m i := by
  rw [taken, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
