import RegScript.Nano.Base
import RegScript.Transaction

namespace RegScript.NanoBase.Auth

/-- Compare the low bits to a literal threshold, highest bit first.
Equality walks down to the next bit; a strict mismatch settles the branch. -/
private def below (limit : Nat) : (k : Nat) → k ≤ w → Body w
  | 0, _ => .reject
  | k+1, h =>
    let next := below limit k (by omega)
    if limit.testBit k then .branch ⟨k, by omega⟩ next .skip
    else .branch ⟨k, by omega⟩ .reject next

private def natural (n : Nat) : Frame w := fun r => n.testBit r.val

private theorem below_eq (n limit k : Nat) (bound : k ≤ w) :
    (run (below limit k bound) (natural n)).isSome = decide (n % 2^k < limit % 2^k) := by
  induction k with
  | zero => simp [below, run, Nat.mod_one]
  | succ k ih =>
    have low := Nat.mod_lt n (Nat.two_pow_pos k)
    have lim := Nat.mod_lt limit (Nat.two_pow_pos k)
    have a := Nat.mod_lt (n / 2^k) (by decide : 0 < 2)
    have b := Nat.mod_lt (limit / 2^k) (by decide : 0 < 2)
    simp only [below, Nat.mod_pow_succ (x := n), Nat.mod_pow_succ (x := limit)]
    by_cases ha : n / 2^k % 2 = 1 <;> by_cases hb : limit / 2^k % 2 = 1
    all_goals
      have hn : n / 2^k % 2 = 0 ∨ n / 2^k % 2 = 1 := by omega
      have hl : limit / 2^k % 2 = 0 ∨ limit / 2^k % 2 = 1 := by omega
      simp_all [Nat.testBit_eq_decide_div_mod_eq, natural, run] <;> omega

def natLt (n limit : Nat) : Bool :=
  let w := max (n.log2 + 1) (limit.log2 + 1)
  (run (below limit w (Nat.le_refl _)) (natural n)).isSome

theorem natLt_eq (n limit : Nat) : natLt n limit = decide (n < limit) := by
  let w := max (n.log2+1) (limit.log2+1)
  have hn : n < 2^w := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  have hl : limit < 2^w := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  exact (below_eq n limit w (Nat.le_refl _)).trans (by simp [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hl])

/-- Little-endian serialization selects eight consecutive wires per byte. -/
private def octet (offset n : Nat) : UInt8 :=
  let bs := List.ofFn fun i : Fin 8 => n.testBit (offset+i.val)
  ⟨(BitVec.ofBoolListLE bs).cast (by simp [bs])⟩

private theorem octet_eq (offset n : Nat) :
    octet offset n = UInt8.ofNat (n >>> offset) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  change ((BitVec.ofBoolListLE (List.ofFn fun i : Fin 8 => n.testBit (offset+i.val))).cast (by simp)).getLsbD j =
    (BitVec.ofNat 8 (n >>> offset)).getLsbD j
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, dite_true, Option.getD_some, Bool.true_and, decide_true]

def le (width n : Nat) := (List.range width).map fun i => octet (8*i) n

theorem le_eq : le = Host.le := by
  funext width n
  simp only [le, Host.le, octet_eq]

def compact (n : Nat) : Bytes :=
  if natLt n 253 then le 1 n else if natLt n 65536 then 253 :: le 2 n
  else if natLt n 4294967296 then 254 :: le 4 n else 255 :: le 8 n

theorem compact_eq : compact = Host.compact := by
  funext n
  simp only [compact, natLt_eq, decide_eq_true_eq, le_eq, Host.compact]

def varBytes (bs : Bytes) := compact bs.length ++ bs

theorem varBytes_eq : varBytes = Host.varBytes := by funext bs; simp only [varBytes, compact_eq, Host.varBytes]

def output (o : Host.Output) := le 8 o.amount.toNat ++ varBytes o.script
def prevout (i : Host.Input) := i.txid.toArray.toList ++ le 4 i.index.toNat

theorem output_eq : output = Host.Output.serialize := by
  funext o
  simp only [output, Host.Output.serialize, le_eq, varBytes_eq]

theorem prevout_eq : prevout = Host.Input.prevout := by
  funext i
  simp only [prevout, Host.Input.prevout, le_eq]

def witnessSize (items : List Bytes) : Nat :=
  (compact items.length).length +
    (items.map (fun b => (compact b.length).length + b.length)).sum

theorem witnessSize_eq : witnessSize = Host.witnessSize := by
  funext items
  simp only [witnessSize, Host.witnessSize, compact_eq]

end RegScript.NanoBase.Auth
