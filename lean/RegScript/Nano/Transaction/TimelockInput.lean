import RegScript.Nano.Transaction.TimelockGate

namespace RegScript.NanoBase.TimelockCompare
open VM TransactionFields ControlBranch CandidateProbe

def field (raw : Layout (total s*8) m) (k : Key s) (i : Nat) : Source m :=
  if h : i<width s k*8 then .pin (raw.pin (wordPin s k ⟨i,h⟩)) else .literal false

def check (s : Shape) (raw : Layout (total s*8) m) (bytes : Nat → BytePins m) (size : Nat) (mode : CTimelock.Mode) : Plan m :=
  gate bytes size (.action (withInput s raw fun i => accepts mode (field raw .version) (field raw .lockTime)
    (field raw (.sequence i)) (fun k => if k<8*size then .pin (bytes (k/8) ⟨k%8,by omega⟩) else .literal false)))

private theorem inputField (tx : Host.Tx) (idx : UInt32) (raw : Layout (total (shape tx)*8) m) (f : Frame m)
    (src : raw.get f=encode tx idx) (k : Key (shape tx)) (x : UInt32) (w : width (shape tx) k=4)
    (source : data tx idx k=Host.le (width (shape tx) k) x.toNat) (i : Nat) :
    (field raw k i).read f=x.toNat.testBit i := by
  by_cases h : i<width (shape tx) k*8
  · simp only [field,dif_pos h,Source.read]
    exact (congrFun src (wordPin _ k ⟨i,h⟩)).trans (word_bit tx idx k x.toNat source _)
  · rw [field,dif_neg h,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 32≤i)))]; rfl

private theorem unsigned_eq (xs : Bytes) (x : Nat) (got : magnitude xs=some x) : x=VM.littleEndian xs := by
  unfold magnitude at got
  split at got <;> try contradiction
  cases rev : xs.reverse with
  | nil =>
    have empty : xs=[] := by simpa using rev
    subst xs; cases got; rfl
  | cons top tail => rw [rev] at got; split at got <;> simp_all

/-- The gate reads the original selected input and its immutable lock
fields. On success every caller pin, including the operand, survives. -/
theorem check_eq (tx : Host.Tx) (idx : UInt32) (raw : Layout (total (shape tx)*8) m) (f : Frame m)
    (src : raw.get f=encode tx idx) (bytes : Nat → BytePins m) (xs : Bytes) (short : xs.length≤5)
    (source : ∀ i (h : i<xs.length),octet f (bytes i)=xs[i]) (mode : CTimelock.Mode) :
    eval (check (shape tx) raw bytes xs.length mode) f = do
      let inp ← tx.inputs[idx.toNat]?
      let amount ← PolicyNumber.timelockAmount xs
      guard (CTimelock.allowed mode.op tx.version tx.lockTime inp.sequence amount.toUInt64)
      return f := by
  unfold check; rw [gate_eq bytes xs short _ f source]
  cases h : PolicyNumber.timelockAmount xs with
  | none => cases tx.inputs[idx.toNat]? <;> rfl
  | some value =>
    have ok := unsigned_eq xs value ((magnitude_eq xs).trans h)
    have cap : value<2^40 := by rw [ok]; exact Nat.lt_of_lt_of_le (little_lt xs) (Nat.pow_le_pow_right (by decide) (by omega))
    have word : value.toUInt64.toNat=value := Nat.mod_eq_of_lt (by omega)
    simp only [Option.isSome_some,if_true,eval,withInput_eq tx idx raw _ f src]
    by_cases active : idx.toNat<(shape tx).inputs.length
    · let j : Fin (shape tx).inputs.length := ⟨idx.toNat,active⟩
      have present : idx.toNat<tx.inputs.length := by simpa [shape] using active
      let inp := tx.inputs[idx.toNat]
      rw [dif_pos active,List.getElem?_eq_getElem present]
      let arg := fun k => if k<8*xs.length then Source.pin (bytes (k/8) ⟨k%8,by omega⟩) else .literal false
      have bits (i) : (arg i).read f=value.toUInt64.toNat.testBit i := by
        rw [word,ok]
        by_cases live : i<8*xs.length
        · have bound : i/8<xs.length := by omega
          rw [little_bit xs i live]
          change (if i<8*xs.length then Source.pin (bytes (i/8) _) else .literal false).read f=_
          rw [if_pos live]
          exact (octet_at f (bytes (i/8)) ⟨i%8,by omega⟩).symm.trans
            (congrArg (fun b : UInt8 => b.toBitVec.getLsbD (i%8)) (source (i/8) bound))
        · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (little_lt xs)
            (Nat.pow_le_pow_right (by decide) (by omega : 8*xs.length≤i)))]
          simp [arg,live,Source.read]
      have proof := accepts_eq mode tx.version tx.lockTime inp.sequence value.toUInt64 (by rw [word]; exact cap)
        (field raw .version) (field raw .lockTime) (field raw (.sequence j)) arg f
        (inputField tx idx raw f src _ _ rfl rfl) (inputField tx idx raw f src _ _ rfl rfl)
        (inputField tx idx raw f src _ _ rfl rfl) bits
      apply proof.trans
      cases good : CTimelock.allowed mode.op tx.version tx.lockTime inp.sequence value.toUInt64 <;> simp [inp,good,guard,failure]
    · have bad : tx.inputs.length≤idx.toNat := by simpa [shape] using active
      rw [dif_neg active,List.getElem?_eq_none bad]; rfl

end RegScript.NanoBase.TimelockCompare
