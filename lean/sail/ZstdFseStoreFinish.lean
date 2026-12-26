import ZstdFseStoreCode

/-! read_fse commits the updated Input only for at least two nonzero
    frequencies. The builder receives the table, log, local frequency
    array and symbol count. Its return jumps to the shared epilogue. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

noncomputable section

def committedInput (w : Registers) (m : RAM) :=
  storeLE (storeLE m 8 (w 12) (w 21)) 8 (w 12+8) (w 9)

def buildRegs (w : Registers) (start : Nat) :=
  put (put (put w 12 (w 2+14)) 11 (w 8)) 1 (address (start+191))

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m : RAM}
  {w : Registers} {fuel start build : Nat}

theorem buildRegs.args (w : Registers) (start : Nat) :
    let t := buildRegs w start
    t 10 = w 10 ∧ t 11 = w 8 ∧ t 12 = w 2+14 ∧ t 13 = w 13 ∧
    t 1 = address (start+191) ∧ ∀ i, i ≠ 1 → i ≠ 11 → i ≠ 12 → t i = w i := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i a b c
  simp only [buildRegs, put, a, b, c, ↓reduceIte]

theorem committedInput.keep {i : Nat} (away : i < w 12 ∨ w 12+16 ≤ i) :
    committedInput w m i = m i := by
  rw [committedInput, store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem committedInput.read (ptr : w 21 < 2^64) (size : w 9 < 2^64) :
    readLE (committedInput w m) 8 (w 12) = w 21 ∧
    readLE (committedInput w m) 8 (w 12+8) = w 9 := by
  refine ⟨(read_same 8 (w 12) ?_).trans (read_store m 8 _ _ ptr), read_store _ 8 _ _ size⟩
  intro i _ hi
  exact store_outside _ _ _ _ _ (.inl hi)

theorem StoreCode.finish (code : StoreCode (loadLinked text 0) start build)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+183) w m) :
    if w 14 < 2 then
      Link.AtPC text domain s (fuel+2) (start+20) (put w 11 2) m
    else w 12+16 ≤ 2^64 → w 2+14 < 2^64 →
      Link.AtPC text domain s (fuel+8) build (buildRegs w start) (committedInput w m) := by
  have guard := code.check rv w
  rw [show rv.plus 0 2 = 2 from rfl] at guard
  split
  · next short =>
    rw [if_pos short] at guard
    exact hit.then_tail image (by decide) guard
  next enough =>
    intro cursor stack
    rw [if_neg enough] at guard
    have ready := hit.then_tail image (by decide) guard
    have log : w 8 < 2^64 := by
      obtain ⟨_, _, run, _⟩ := hit
      obtain ⟨v, val, _⟩ := run.gprs ⟨7, by decide⟩
      change v.toNat = w 8 at val
      exact val ▸ v.isLt
    have call : Link.AtPC text domain s (fuel+6) (start+189)
        (put (put w 12 (w 2+14)) 11 (w 8)) (committedInput w m) := by
      apply ready.then_segment image (k := 4) (by decide)
      rw [code.prepare]
      change Link.Reaches domain
        (.write 8 (rv.plus (w 12) 0) (w 21) <|
        .write 8 (rv.plus (w 12) 8) (w 9) <|
        .tail (address (start+189))
          (put (put (put w 11 2) 12 (rv.plus (w 2) 14)) 11 (rv.plus (w 8) 0))) m _
      have regs : put (put (put w 11 2) 12 (w 2+14)) 11 (w 8) =
          put (put w 12 (w 2+14)) 11 (w 8) := by
        funext i
        by_cases eq : i = 11 <;> simp [put, eq]
      rw [show rv.plus (w 12) 0 = w 12 from Nat.mod_eq_of_lt (by omega),
        show rv.plus (w 12) 8 = w 12+8 from Nat.mod_eq_of_lt (by omega),
        show rv.plus (w 2) 14 = w 2+14 from Nat.mod_eq_of_lt stack,
        show rv.plus (w 8) 0 = w 8 from Nat.mod_eq_of_lt log, regs]
      exact Link.Reaches.store rfl (Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _))
    exact call.then_tail image (by decide) (Replay.direct_call code.call _)

theorem StoreCode.afterBuilder (code : StoreCode (loadLinked text 0) start build)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+191) w m) :
    Link.AtPC text domain s (fuel+2) (start+21) (put w 11 1) m :=
  hit.then_tail image (by decide) (code.success rv w)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
