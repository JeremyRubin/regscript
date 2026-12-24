import RegScript.CSource.Batch.Read

namespace RegScript.CSource.BatchAge
open BatchDecode (program program_eq)
open ReleaseBatch (Arg nextAge delta)

/-- Shift in uint32_t before promotion. The conditional negation,
bias subtraction and sum with the previous age all use int64_t. -/
def change (n : UInt32) : Int64 :=
  let half := Int64.ofNat (n >>> program.shift.toUInt32).toNat
  if n &&& program.signMask.toUInt32 = 0 then half
  else -half - Int64.ofNat program.negativeBias

def age (previous n : UInt32) : Int64 := Int64.ofNat previous.toNat + change n

def distance (previous n : UInt32) : Option Nat :=
  let a := age previous n
  if a < 0 then none else some a.toUInt64.toNat

theorem change_eq (n : UInt32) : (change n).toInt = delta n.toNat := by
  rw [change,program_eq]
  change (if n &&& 1 = 0 then Int64.ofNat (n >>> 1).toNat
    else -Int64.ofNat (n >>> 1).toNat - 1).toInt = _
  have low : n &&& 1 = 0 ↔ n.toNat % 2 = 0 := by
    rw [← UInt32.toNat_inj,UInt32.toNat_and]
    simp
  have shifted : (n >>> 1).toNat = n.toNat / 2 := by
    rw [UInt32.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  have bound := n.toNat_lt
  simp only [shifted,low,delta]
  split
  · exact Int64.toInt_ofNat_of_lt (by omega)
  · rw [Int64.toInt_sub, Int64.toInt_neg_ofNat_of_le (by omega),
      show (1 : Int64).toInt = 1 from rfl]
    exact Int.bmod_eq_of_le (by omega) (by omega)

theorem age_eq (previous n : UInt32) : (age previous n).toInt = nextAge previous.toNat n.toNat := by
  have bound := previous.toNat_lt
  have fits := ReleaseBatch.age_fits_int64 previous.toNat_lt n.toNat_lt
  rw [age,Int64.toInt_add,Int64.toInt_ofNat_of_lt (by omega),change_eq]
  exact Int.bmod_eq_of_le fits.1 fits.2

theorem distance_eq (previous n : UInt32) :
    distance previous n =
      if 0 ≤ nextAge previous.toNat n.toNat then some (nextAge previous.toNat n.toNat).toNat
      else none := by
  rw [distance,← age_eq]
  by_cases neg : age previous n < 0
  · have lt := Int64.lt_iff_toInt_lt.mp neg
    rw [Int64.toInt_zero] at lt
    simp [neg,lt]
  · have good : 0 ≤ (age previous n).toInt := by
      rw [Int64.lt_iff_toInt_lt,Int64.toInt_zero] at neg
      omega
    have ge : 0 ≤ age previous n := Int64.le_iff_toInt_le.mpr good
    simp only [neg,good,↓reduceIte,Int64.toNat_toUInt64_of_le ge,Int64.toNatClampNeg]

/-- Relate both uint32_t argument fields to the natural numbers in the
wire grammar. A successful read cannot lose any bits in the conversion. -/
def asWord : Arg → Arg
  | .literal v => .literal v
  | .fromBank selector n => .fromBank selector.toUInt32.toNat n.toUInt32.toNat

theorem lossless {cursors : Nat} {wire rest : Bytes} {a : Arg}
    (ok : ReleaseBatch.readArg cursors wire = some (a,rest)) : asWord a = a := by
  simp only [ReleaseBatch.readArg,bind,Option.bind_eq_some_iff,Prod.exists] at ok
  obtain ⟨selector,_,first,n,_,second,out⟩ := ok
  split at out <;>
    simp only [Option.bind_eq_some_iff,Prod.exists,pure,Option.some.injEq,Prod.mk.injEq] at out
  · obtain ⟨_,_,_,_,_,rfl,_⟩ := out
    rfl
  · obtain ⟨_,_,rfl,_⟩ := out
    have sel : selector < 2^32 := of_decide_eq_true (Option.filter_eq_some_iff.mp first).2
    have fits : n < 2^32 := of_decide_eq_true (Option.filter_eq_some_iff.mp second).2
    simp [asWord,Nat.toUInt32,UInt32.toNat_ofNat_of_lt' sel,UInt32.toNat_ofNat_of_lt' fits]

theorem argument_bind {wire : Bytes} {sizeMax : Nat} {r : Reader} (live : r.Live wire sizeMax)
    (cursors : Nat) {f : Arg × Reader → Option α} {g : Arg × Bytes → Option α}
    (step : ∀ a next, Reader.Live next wire sizeMax →
      f (a,next) = g (asWord a,next.unread wire)) :
    (BatchRead.argument cursors wire r >>= f) =
      (ReleaseBatch.readArg cursors (r.unread wire) >>= g) := by
  refine (BatchRead.argument_bind live cursors (g := fun p => g (asWord p.1,p.2)) step).trans ?_
  cases ok : ReleaseBatch.readArg cursors (r.unread wire) with
  | none => rfl
  | some p =>
    obtain ⟨a,t⟩ := p
    simp only [bind,Option.bind_some,lossless ok]

end RegScript.CSource.BatchAge
