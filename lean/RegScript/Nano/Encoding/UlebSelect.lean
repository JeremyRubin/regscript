import RegScript.Nano.Encoding.UlebPacket

namespace RegScript.NanoBase.UlebSelect

abbrev BytePins (n : Nat) := Nat → Fin 8 → Fin n
abbrev Handler (n : Nat) := Nat → Nat → Body n

/-- A field selecting a subsequent input range needs only values bounded
by that range. At every continuation digit the remaining bound shrinks
by a factor of 128. No case below an impossible prefix is generated. -/
def compile (pins : BytePins n) (available cap : Nat) (first : Bool) (next : Handler n) : Nat → Body n
  | 0 => .reject
  | fuel+1 =>
    if available=0 then .reject else
    select (byteBits (pins 0)) 0 fun b =>
      if b < 128 then (if b ≤ cap ∧ (first ∨ 0<b) then next b 1 else .reject)
      else
        let lo := b%128
        if cap < lo+128 then .reject else
        compile (fun i => pins (i+1)) (available-1) ((cap-lo)/128) false
          (fun v used => next (lo+128*v) (used+1)) fuel

private def value (fuel cap : Nat) (first : Bool) (bs : List UInt8) : Option (Nat × Nat) := do
  let (v,rest) ← ReleaseBatch.readDigits fuel bs
  guard (v≤cap ∧ (first ∨ 0<v))
  return (v,bs.length-rest.length)

private theorem tail_le (fuel : Nat) (bs rest : List UInt8) (v : Nat)
    (h : ReleaseBatch.readDigits fuel bs = some (v,rest)) : rest.length ≤ bs.length := by
  induction fuel generalizing bs rest v with
  | zero => contradiction
  | succ fuel ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [ReleaseBatch.readDigits] at h
      split at h
      · cases h; simp
      · cases e : ReleaseBatch.readDigits fuel bs with
        | none => simp [e] at h
        | some p =>
          obtain ⟨high,endBs⟩ := p
          by_cases positive : 0<high
          · simp [e,guard,positive] at h
            obtain ⟨_,rfl⟩ := h
            exact Nat.le_trans (ih bs endBs high e) (by simp)
          · simp [e,guard,positive,failure] at h

private theorem value_cons (fuel cap : Nat) (first : Bool) (b : UInt8) (bs : List UInt8) :
    value (fuel+1) cap first (b::bs) =
      if b.toNat<128 then (if b.toNat≤cap ∧ (first ∨ 0<b.toNat) then some (b.toNat,1) else none)
      else if cap < b.toNat%128+128 then none else
      (value fuel ((cap-b.toNat%128)/128) false bs).map (fun p => (b.toNat%128+128*p.1,p.2+1)) := by
  by_cases short : b.toNat<128
  · simp [value,ReleaseBatch.readDigits,short,guard,failure]
    split <;> rfl
  have low : b.toNat-128 = b.toNat%128 := by have := b.toNat_lt; omega
  cases q : ReleaseBatch.readDigits fuel bs with
  | none => simp [value,ReleaseBatch.readDigits,q,short]
  | some p =>
    obtain ⟨hi,more⟩ := p
    have len := tail_le fuel bs more hi q
    have cursor : (b::bs).length-more.length = bs.length-more.length+1 := by simp; omega
    by_cases positive : 0<hi
    · have nz : 0<b.toNat%128+128*hi := by omega
      by_cases small : cap < b.toNat%128+128
      · have excess : ¬b.toNat%128+128*hi≤cap := by omega
        simp [value,ReleaseBatch.readDigits,short,small,q,positive,low,excess,guard,failure]
      · have equiv : b.toNat%128+128*hi ≤ cap ↔ hi ≤ (cap-b.toNat%128)/128 := by omega
        by_cases fit : b.toNat%128+128*hi ≤ cap
        · simp [value,ReleaseBatch.readDigits,short,small,q,positive,low,fit,equiv.mp fit,nz,guard]
          omega
        · simp [value,ReleaseBatch.readDigits,short,small,q,positive,low,fit,mt equiv.mpr fit,guard,failure]
    · simp [value,ReleaseBatch.readDigits,short,q,positive,guard,failure]

def Encoded (pins : BytePins n) (f : Frame n) (bs : List UInt8) :=
  ∀ i (h : i<bs.length) bit, f (pins i bit) = bs[i].toBitVec.getLsbD bit.val

private theorem compile_value (fuel : Nat) (pins : BytePins n) (bs : List UInt8) (cap : Nat)
    (first : Bool) (next : Handler n) (f : Frame n) (enc : Encoded pins f bs) :
    run (compile pins bs.length cap first next fuel) f =
      (value fuel cap first bs).bind (fun p => run (next p.1 p.2) f) := by
  induction fuel generalizing pins bs cap first next with
  | zero => rfl
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have head : ∀ i, f (pins 0 i) = b.toBitVec.getLsbD i.val := fun i => enc 0 (by simp) i
      have tail : Encoded (fun i => pins (i+1)) f bs := fun i hi bit => enc (i+1) (by simp [hi]) bit
      rw [compile,if_neg (by simp : (b::bs).length ≠ 0),select_byte _ _ _ head,value_cons]
      by_cases short : b.toNat<128
      · by_cases fit : b.toNat≤cap ∧ (first ∨ 0<b.toNat) <;> simp [short,fit,run]
      · by_cases small : cap<b.toNat%128+128
        · simp [short,small,run]
        · simp only [short,if_false,small,List.length_cons,Nat.add_sub_cancel,ih (fun i => pins (i+1)) bs _ false _ tail,
            Option.bind_map,Function.comp_def]

def bounded (bs : List UInt8) (cap : Nat) : Option (Nat × Nat) := do
  let (v,rest) ← ReleaseBatch.u32 bs
  guard (v≤cap)
  return (v,bs.length-rest.length)

private def packed (bs : List UInt8) (cap : Nat) : Option (Nat × Nat) := do
  let (v,rest) ← Uleb.Packet.read bs
  guard (v≤cap)
  return (v,bs.length-rest.length)

@[csimp] private theorem packed_eq : bounded = packed := by
  funext bs cap
  simp only [bounded,packed,Uleb.Packet.read_eq]

theorem bounded_eq (pins : BytePins n) (bs : List UInt8) (cap : Nat)
    (next : Handler n) (f : Frame n) (enc : Encoded pins f bs) :
    run (compile pins bs.length (min cap (2^32-1)) true next 5) f =
      (bounded bs cap).bind (fun p => run (next p.1 p.2) f) := by
  rw [compile_value _ _ _ _ _ _ _ enc]
  congr 1
  unfold value bounded ReleaseBatch.u32
  cases h : ReleaseBatch.readDigits 5 bs with
  | none => rfl
  | some p =>
    obtain ⟨v,rest⟩ := p
    by_cases fits : v≤cap <;> by_cases u32 : v < 4294967296 <;>
      simp [Option.filter,guard,fits,u32,Nat.le_min,failure] <;> first | omega | (split <;> simp_all <;> omega)

end RegScript.NanoBase.UlebSelect
