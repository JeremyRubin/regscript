import RegScript.RV64
import RegScript.RVLeaves
import RegScript.CSourceCompute

/-! Hash prices for the ordinary and declared banks. The proof uses the
restricted pricing expressions checked against Clang in CSourceCompute.
All seven entries return without accessing data memory. -/
namespace RegScript.RVPricing
open RV64 RestrictedC

set_option maxRecDepth 900
set_option maxHeartbeats 600000

private def narrow (m : Alu) (x : Nat) := m.right (m.left x 32) 32
private def padded (m : Alu) (x : Nat) := m.right (m.plus x 72) 6
private def rounded (m : Alu) (x : Nat) := m.right (m.plus x 7) 3

private theorem narrow_eq {n : Nat} (h : n < 2^32) : narrow rv n = n := by
  simp only [narrow, rv, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

private theorem padded_eq {n : Nat} (h : n + 72 < 2^64) :
    padded rv n = Compute.blocks n := by
  simp only [padded, rv, add, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow]
  rfl

private theorem sum {x y : Nat} (small : x + y < 2^64) : add x y = x + y :=
  Nat.mod_eq_of_lt small

private theorem exec_blocks (m : Alu) (r : Registers) :
    run m (load blocksBytes 0) 3 0 r = .ret (padded m (r 10)) := by rfl

theorem call_blocks (r : Registers) {n : Nat} (small : n + 72 < 2^64) :
    (call blocksBytes 3 n (r 11) r).matches [] (Pricing.blocksProgram.run Pricing.generated fun _ => n) := by
  rw [call, exec_blocks]
  exact padded_eq small

private theorem exec_vector (m : Alu) (r : Registers) :
    run m (load vectorWorkBytes 0) 6 0 r =
      .ret (m.plus (rounded m (r 11)) (padded m (r 10))) := by rfl

theorem call_vector (r : Registers) {n parts : Nat} (len : n + 72 < 2^64)
    (count : parts + 7 < 2^64) :
    (call vectorWorkBytes 6 n parts r).matches [] (Pricing.vector.run Pricing.generated fun
      | .length => n | .parts => parts | _ => 0) := by
  rw [call, exec_vector]
  change add (rounded rv parts) (padded rv n) = (n + 72) / 64 + (parts + 7) / 8
  rw [padded_eq len]
  simp only [rounded, rv, add, Nat.shiftRight_eq_div_pow, Compute.blocks]
  omega

private theorem exec_path_blocks (m : Alu) (r : Registers) :
    run m (load pathBlocksBytes 0) 14 0 r =
      .ret (m.plus (m.mul (m.right (m.minus (m.plus (r 10) 72) (narrow m (r 11))) 6)
        (narrow m (r 13))) (m.mul (padded m (r 10)) (narrow m (r 12)))) := by rfl

theorem call_path_blocks (r : Registers) {n size depth leaf : Nat}
    (len : n ≤ 1024) (part : size ≤ n) (d : depth ≤ 127) (f : leaf ≤ 1) :
    (call4 pathBlocksBytes 14 n size depth leaf r).matches [] (Pricing.pathBlocks.run Pricing.generated fun
      | .preimage => n | .size => size | .depth => depth | .leaf => leaf | _ => 0) := by
  rw [call4, exec_path_blocks]
  change add (mul (sub (add n 72) (narrow rv size) >>> 6) (narrow rv leaf))
    (mul (padded rv n) (narrow rv depth)) =
      depth * Compute.blocks n + leaf * Compute.blocks (n - size)
  have red : sub (add n 72) size >>> 6 = Compute.blocks (n - size) := by
    rw [Nat.shiftRight_eq_div_pow, sub, add, Compute.blocks]
    omega
  rw [narrow_eq (by omega), narrow_eq (by omega), narrow_eq (by omega), red,
    padded_eq (by omega), Nat.mul_comm depth, Nat.mul_comm leaf]
  have p := Nat.mul_le_mul (show Compute.blocks n ≤ 17 by unfold Compute.blocks; omega) d
  have q := Nat.mul_le_mul (show Compute.blocks (n-size) ≤ 17 by unfold Compute.blocks; omega) f
  unfold add mul
  omega

private def pathSetup (m : Alu) (d : Nat) := rounded m (narrow m (m.plus d 2))

private theorem setup_eq {d : Nat} (h : d ≤ 127) : pathSetup rv d = (2 + d + 7) / 8 := by
  change rounded rv (narrow rv (add d 2)) = _
  rw [sum (by omega), narrow_eq (by omega)]
  simp only [rounded, rv, add, Nat.shiftRight_eq_div_pow]
  omega

private theorem exec_path (m : Alu) (r : Registers) :
    run m (load pathWorkBytes 0) 14 0 r =
      .ret (m.plus (m.plus (m.plus (m.plus (r 10) (narrow m (r 11))) (narrow m (r 12)))
        (pathSetup m (r 11))) 1) := by rfl

theorem call_path (r : Registers) {logical depth leaf : Nat}
    (len : logical ≤ 4000000) (d : depth ≤ 127) (f : leaf ≤ 1) :
    (call3 pathWorkBytes 14 logical depth leaf r).matches [] (Pricing.path.run Pricing.generated fun
      | .logical => logical | .depth => depth | .leaf => leaf | _ => 0) := by
  rw [call3, exec_path]
  change add (add (add (add logical (narrow rv depth)) (narrow rv leaf))
    (pathSetup rv depth)) 1 = 1 + (2 + depth + 7) / 8 + logical + depth + leaf
  rw [setup_eq d, narrow_eq (by omega), narrow_eq (by omega)]
  unfold add
  omega

private theorem exec_declared_path (m : Alu) (r : Registers) :
    run m (load declaredPathWorkBytes 0) 15 0 r =
      .ret (m.plus (m.plus (pathSetup m (r 11))
        (m.mul (m.plus (padded m (r 10)) 1) (narrow m (m.plus (r 12) (r 11))))) 1) := by rfl

theorem call_declared_path (r : Registers) {n depth leaf : Nat}
    (len : n ≤ 1024) (d : depth ≤ 127) (f : leaf ≤ 1) :
    (call3 declaredPathWorkBytes 15 n depth leaf r).matches [] (Compute.path n depth leaf) := by
  rw [call3, exec_declared_path]
  change add (add (pathSetup rv depth) (mul (add (padded rv n) 1)
    (narrow rv (add leaf depth)))) 1 = _
  have b : Compute.blocks n + 1 ≤ 18 := by unfold Compute.blocks; omega
  have p := Nat.mul_le_mul b (show depth + leaf ≤ 128 by omega)
  rw [setup_eq d, padded_eq (by omega), sum (x := leaf) (by omega), narrow_eq (by omega),
    sum (x := Compute.blocks n) (by omega), Nat.add_comm leaf depth, Compute.path,
    Nat.mul_comm (depth + leaf)]
  unfold add mul
  omega

private def chain (m : Alu) (pre parts width size rounds : Nat) : Trace :=
  let setup := m.plus (m.right (m.plus parts 9) 3) 1
  if rounds = 0 then .ret setup else
  let pre := m.plus pre 0
  let tail := m.plus (m.plus (m.mask pre 63) (narrow m width)) (narrow m size)
  .ret (m.plus (m.plus setup (m.right pre 6)) (m.mul (padded m tail) (narrow m rounds)))

private theorem exec_chain (m : Alu) (r : Registers) :
    run m (load chainWorkBytes 0) 21 0 r = chain m (r 10) (r 11) (r 12) (r 13) (r 14) := by rfl

theorem call_chain (r : Registers) {pre parts width size rounds : Nat}
    (len : pre + width + size ≤ 1024) (count : parts ≤ 62) (h : rounds ≤ 255) :
    (call5 chainWorkBytes 21 pre parts width size rounds r).matches [] (Pricing.chain.run Pricing.generated fun
      | .pre => pre | .parts => parts | .width => width | .size => size
      | .rounds => rounds | _ => 0) := by
  rw [call5, exec_chain]
  let setup := 1 + (parts + 9) / 8
  change (chain rv pre parts width size rounds).matches []
    (if rounds = 0 then setup else
      setup + pre / 64 + rounds * Compute.blocks (pre % 64 + width + size))
  have start : add (add parts 9 >>> 3) 1 = setup := by
    rw [Nat.shiftRight_eq_div_pow, add, add]
    unfold setup
    omega
  have mask : pre &&& 63 = pre % 64 := Nat.and_two_pow_sub_one_eq_mod pre 6
  have b : Compute.blocks (pre % 64 + width + size) ≤ 18 := by unfold Compute.blocks; omega
  have p := Nat.mul_le_mul b h
  unfold chain
  change (if rounds = 0 then Trace.ret (add (add parts 9 >>> 3) 1) else
    .ret (add (add (add (add parts 9 >>> 3) 1) (add pre 0 >>> 6))
      (mul (padded rv (add (add (add pre 0 &&& 63) (narrow rv width)) (narrow rv size)))
        (narrow rv rounds)))).matches [] _
  rw [start, show add pre 0 = pre by unfold add; omega, mask,
    narrow_eq (by omega), narrow_eq (by omega), narrow_eq (by omega),
    sum (x := pre % 64) (by omega), sum (x := pre % 64 + width) (by omega),
    padded_eq (by omega), Nat.shiftRight_eq_div_pow, Nat.mul_comm rounds]
  split
  · rfl
  · simp only [Trace.matches, Trace.reaches, add, mul, setup]
    omega

/-- The compiler creates a mask by comparing rounds with the
sign-extended word decrement. Exactly zero rounds gives a zero mask. -/
private def revisits (m : Alu) (n : Nat) :=
  let prev := m.addWord n (2^64 - 1)
  narrow m (m.mask (m.plus (m.ltU n prev) (2^64 - 1)) prev)

private theorem revisits_eq {n : Nat} (bound : n ≤ 255) : revisits rv n = n - 1 := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    simp only [revisits, rv, Nat.succ_sub_one]
    have dec : addw (n+1) (2^64-1) = n := by unfold addw sx; split <;> omega
    rw [dec, sltu, if_neg (by omega), show add 0 (2^64-1) = 2^64-1 by decide,
      Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
    exact narrow_eq (by omega)

private def chainTotal (m : Alu) (parts cost visits : Nat) :=
  let setup := m.right (m.plus parts 9) 3
  m.plus (m.plus (m.plus setup cost) (rounded m visits)) 1

private def chainBlocks (m : Alu) (pre width size rounds : Nat) :=
  let size' := m.plus (m.plus pre (narrow m width)) (narrow m size)
  m.mul (padded m size') (narrow m rounds)

private theorem exec_declared (m : Alu) (r : Registers) :
    run m (load declaredChainWorkBytes 0) 26 0 r =
      .ret (chainTotal m (r 11) (chainBlocks m (r 10) (r 12) (r 13) (r 14))
        (m.mul (r 11) (revisits m (r 14)))) := by rfl

private theorem blocks_exact {pre width size rounds : Nat}
    (len : pre + width + size ≤ 1024) (h : rounds ≤ 255) :
    chainBlocks rv pre width size rounds = rounds * Compute.blocks (pre + width + size) := by
  have b : Compute.blocks (pre + width + size) ≤ 17 := by unfold Compute.blocks; omega
  have p := Nat.mul_le_mul b h
  change mul (padded rv (add (add pre (narrow rv width)) (narrow rv size))) (narrow rv rounds) = _
  rw [narrow_eq (by omega), narrow_eq (by omega), narrow_eq (by omega),
    sum (x := pre) (by omega), sum (x := pre + width) (by omega), padded_eq (by omega),
    Nat.mul_comm rounds]
  exact Nat.mod_eq_of_lt (by omega)

private theorem visits_exact {parts rounds : Nat} (count : parts ≤ 62) (h : rounds ≤ 255) :
    mul parts (revisits rv rounds) = (rounds-1) * parts := by
  have q := Nat.mul_le_mul count (show rounds-1 ≤ 254 by omega)
  rw [revisits_eq h, Nat.mul_comm (rounds-1)]
  exact Nat.mod_eq_of_lt (by omega)

private theorem declared_nat {parts cost visits : Nat}
    (count : parts ≤ 62) (price : cost ≤ 255 * 17) (more : visits ≤ 254 * 62) :
    chainTotal rv parts cost visits =
      1 + (parts + 2 + 7) / 8 + cost + (visits + 7) / 8 := by
  simp only [chainTotal, rounded, rv, add, Nat.shiftRight_eq_div_pow]
  omega

theorem call_declared_chain (r : Registers) {pre parts width size rounds : Nat}
    (len : pre + width + size ≤ 1024) (count : parts ≤ 62) (h : rounds ≤ 255) :
    (call5 declaredChainWorkBytes 26 pre parts width size rounds r).matches []
      (Compute.chain pre parts width size rounds) := by
  have b : Compute.blocks (pre + width + size) ≤ 17 := by unfold Compute.blocks; omega
  have p := Nat.mul_le_mul h b
  have q := Nat.mul_le_mul (show rounds-1 ≤ 254 by omega) count
  rw [call5, exec_declared, Trace.matches, Trace.reaches]
  have step := congr (congrArg (chainTotal rv parts) (blocks_exact len h)) (visits_exact count h)
  exact step.trans (declared_nat count p q)

end RegScript.RVPricing
