import RegScript.CSource.Witness.Select

namespace RegScript.CSource.Witness

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Check

def recognized (b : UInt8) : Bool :=
  b == 0xe9 || b == 0xf7 || b == 0xdb

def validControl (c : Buffer) : Bool :=
  decide (c.length ≤ 4097) && c.length % 32 == 1 && c.head?.any recognized

def validAnnex (a : Buffer) : Bool := a.head? == some 0x50

def withinBudget (n physical : Nat) (d : Bool) : Option UInt32 → Bool
  | none => true
  | some t => d && decide (t.toNat ≤ 16000000) && decide (n ≤ 16 * physical)

theorem has_annex (s : Locals) (auth : Authenticate) :
    test s auth plan.hasAnnex = some (s.count == 4) := by rfl

private def disj (x y : Option Bool) : Option Bool := do
  if ← x then some true else y

private def conj (x y : Option Bool) : Option Bool := do
  if ← x then y else some false

private theorem disj_eq (x y : Bool) : disj (some x) (some y) = some (x || y) := by cases x <;> rfl
private theorem conj_eq (x y : Bool) : conj (some x) (some y) = some (x && y) := by cases x <;> rfl

private theorem byte_eq (x y : UInt8) : (x.toNat == y.toNat) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, UInt8.toNat_inj]

private theorem gt_eq (x y : Nat) : decide (x > y) = !decide (x ≤ y) := by
  apply Bool.eq_iff_iff.mpr
  simp

theorem annex (s : Locals) (auth : Authenticate) (a : Buffer) :
    test {s with annex := some a} auth plan.badAnnex = some (!validAnnex a) := by
  cases a with
  | nil => rfl
  | cons b tail =>
    change disj (some (!(tail.length + 1 != 0))) (some (b.toNat != (0x50 : UInt8).toNat)) = _
    rw [disj_eq]
    simp only [bne, byte_eq]
    simp [validAnnex]

private def checks (n : Nat) (b : UInt8) :=
  disj (disj (some (decide (n > 4097))) (some (n % 32 != 1)))
    (conj (conj (some (b.toNat != (0xe9 : UInt8).toNat)) (some (b.toNat != (0xf7 : UInt8).toNat)))
      (some (b.toNat != (0xdb : UInt8).toNat)))

theorem control (s : Locals) (auth : Authenticate) :
    test s auth plan.badControl = some (!validControl s.control) := by
  obtain ⟨count,p,c,a,n,t,d⟩ := s
  cases c with
  | nil => rfl
  | cons b tail =>
    change checks (tail.length + 1) b = some (!validControl (b :: tail))
    simp only [checks, disj_eq, conj_eq, bne, byte_eq, gt_eq]
    simp [validControl, recognized]

theorem declared (s : Locals) (auth : Authenticate) (b : UInt8) (tail : Buffer) :
    test {s with control := b :: tail} auth plan.declared = some (b == 0xdb) := by
  change some (b.toNat == (0xdb : UInt8).toNat) = _
  rw [byte_eq]

theorem balance (s : Locals) (auth : Authenticate) (d : Bool) (bound : s.physical ≤ maxWitness) :
    test {s with declared := some d} auth plan.badBalance =
      some (!withinBudget s.code.length s.physical d s.ticks) := by
  obtain ⟨count,p,c,a,n,t,old⟩ := s
  change n ≤ 4000000 at bound
  cases t with
  | none => rfl
  | some t =>
    change conj (some true) (disj (disj (some (!d)) (some (decide (t.toNat > 16000000))))
      (some (decide (p.length > 16 * n % 2^64)))) = some (!withinBudget p.length n d (some t))
    simp only [conj_eq, disj_eq, gt_eq, Nat.mod_eq_of_lt (show 16 * n < 2^64 by omega)]
    simp [withinBudget]

theorem callback (s : Locals) (auth : Authenticate) :
    test s auth plan.denied = some (!auth s.code s.control s.annex) := by rfl

end Check

end RegScript.CSource.Witness
