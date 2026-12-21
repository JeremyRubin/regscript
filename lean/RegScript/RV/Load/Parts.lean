import RegScript.RV.Load.Advance

namespace RegScript.RVReadLiterals
open RV64 Zstd RestrictedC

set_option maxRecDepth 16384
set_option maxHeartbeats 350000

private theorem wrapped_sub {n w modulus : Nat} (lo : w ≤ n) (hi : n < modulus) :
    (n+(modulus-w))%modulus = n-w := by
  rw [show n+(modulus-w) = modulus+(n-w) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- Chain every cursor store into the next jump's RAM. The pointer
for each new stream is computed from the previous base and size. -/
theorem drive_parts {r s : Registers} {initial m : RAM} {f src count j : Nat}
    {input : ByteArray} {run : Trace × RAM}
    (area : FourArea r f src input) (live : Live r initial f src input s m)
    (small : count < 2^31) (enough : 6 ≤ count) (table : 6 ≤ input.size)
    (total : s 10 = count) (segment : s 11 = zstdLiteralProgram.segment count)
    (record : s 13 = r 13) (base : s 14 = src) (size : s 20 = input.size)
    (time : 204 ≤ j) (step : run = (execute rv code j 166 s).drive m) :
    Complete r m src run (readFour input count) := by
  have fits := area.fits
  -- Keep the ALU symbolic until the operands are explicit. Reducing
  -- addition at the immediate 2^64-6 can exhaust the kernel's memory.
  have len : Jump.first.available rv s = input.size-6 := by
    have formula (a : Alu) : Jump.first.available a s = a.plus (s 20) (2^64-6) := rfl
    have add (x y : Nat) : rv.plus x y = (x+y)%2^64 := rfl
    rw [formula, size, add]
    exact wrapped_sub table (by omega : input.size < 2^64)
  have ptr : Jump.first.pointer rv s = src+6 := by
    change rv.plus (s 14) 6 = _
    rw [base]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [readFour, guard, if_pos enough, bind, pure, Option.bind_some]
  refine Jump.first.advance (j := j) area live total segment record base len ptr
    ⟨Nat.le_refl 6, table⟩ (by change 63 ≤ j; omega) step ?_
  intro a ja sa ma fa ta ea liveA ca wa nextA
  obtain ⟨ra, ba, pa, na, la⟩ := nextA
  change j ≤ ja+48 at ta
  have ptrB : Jump.second.pointer rv sa = src+(6+a.1.size) := by
    change rv.plus (sa 16) (sa 12) = _
    rw [pa, na, ← Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  have lenB : Jump.second.available rv sa = input.size-(6+a.1.size) := by
    rw [← Nat.sub_sub]
    exact la
  refine Jump.second.advance (j := ja) area liveA ca wa ra ba lenB ptrB
    ⟨by omega, fa⟩ (by change 63 ≤ ja; omega) ea ?_
  intro b jb sb mb fb tb eb liveB cb wb nextB
  obtain ⟨rb, bb, pb, nb, lb⟩ := nextB
  change ja ≤ jb+48 at tb
  have ptrC : Jump.third.pointer rv sb = src+(6+a.1.size+b.1.size) := by
    change rv.plus (sb 16) (sb 15) = _
    rw [pb, nb, ← Nat.add_assoc src (6+a.1.size) b.1.size]
    exact Nat.mod_eq_of_lt (by omega)
  have lenC : Jump.third.available rv sb = input.size-(6+a.1.size+b.1.size) := by
    rw [← Nat.sub_sub]
    exact lb
  refine Jump.third.advance (j := jb) area liveB cb wb rb bb lenC ptrC
    ⟨by omega, fb⟩ (by change 61 ≤ jb; omega) eb ?_
  intro c jc sc mc fc tc ec liveC cc wc next
  change jb ≤ jc+46 at tc
  have last := drive_end (j := jc) (run := run) area liveC fc small enough cc wc next (by omega) ec
  cases hd : readEnd input count (6+a.1.size+b.1.size+c.1.size) with
  | none =>
    rw [hd] at last
    exact last
  | some d =>
    rw [hd] at last
    rw [Option.bind_some, Complete]
    dsimp only [Four.memory]
    unfold mc mb ma at last
    simp only [Nat.add_assoc] at last ⊢
    exact last

end RegScript.RVReadLiterals
