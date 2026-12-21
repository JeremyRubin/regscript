import RegScript.RV64
import RegScript.RVLeaves
import RegScript.ZstdSequences

/-! The compiled repeat-offset lookup reads the selected distance
before shifting the recent entries in place. Word operands and the
returned distance use the sign-extended RV64 ABI representation. -/
namespace RegScript.RVOffset
open RV64 Zstd

def replacePair (p first offset : Nat) : List Event :=
  [.read 4 p first, .write 4 p offset, .write 4 (p+4) first]

def push (p : Nat) (r : Recent) (offset : Nat) : List Event :=
  .read 4 (p+4) r.second :: .write 4 (p+8) r.second :: replacePair p r.first offset

def events (p : Nat) (value : Offset) (noLit : Bool) (r : Recent) : List Event :=
  if 3 < value.val then push p r (value.val-3)
  else if value.val + noLit.toNat = 1 then [.read 4 p r.first]
  else if value.val + noLit.toNat = 2 then
    .read 4 (p+4) r.second :: replacePair p r.first r.second
  else if value.val + noLit.toNat = 3 then .read 4 (p+8) r.third :: push p r r.third
  else .read 4 p r.first :: push p r (r.first-1)

private def replaceTrace (m : Alu) (p offset : Nat) : Trace :=
  .read 4 (m.plus p 0) fun a =>
    .write 4 (m.plus p 0) (m.low offset) <|
    .write 4 (m.plus p 4) (m.low (m.signed 32 a)) (.ret offset)

private def pushTrace (m : Alu) (p offset : Nat) : Trace :=
  .read 4 (m.plus p 4) fun b =>
    .write 4 (m.plus p 8) (m.low (m.signed 32 b)) (replaceTrace m p offset)

private def selectTrace (m : Alu) (p value noLit : Nat) : Trace :=
  if m.plus 0 3 < value then pushTrace m p (m.addWord value (2^64-3))
  else
    let i := m.addWord (m.plus value noLit) (2^64-1)
    if i = m.plus 0 3 then
      .read 4 (m.plus p 0) fun a => pushTrace m p (m.addWord (m.signed 32 a) (2^64-1))
    else if i ≠ 0 then
      let q := m.plus p (m.right (m.left i 32) 30)
      .read 4 (m.plus q 0) fun x =>
        if i = m.plus 0 1 then replaceTrace m p (m.signed 32 x)
        else pushTrace m p (m.signed 32 x)
    else .read 4 (m.plus p 0) fun a => .ret (m.signed 32 a)

set_option maxRecDepth 4096 in
private theorem run_offset (m : Alu) (s : Registers) :
    run m (load resolveOffsetBytes 0) 18 0 s = selectTrace m (s 12) (s 10) (s 11) := by rfl

private theorem low {x : Nat} (small : x < 2^32) : sx 32 x % 2^32 = x := by
  unfold sx
  split <;> omega

private theorem subtract {x d : Nat} (small : x < 2^32) (fits : d ≤ x) :
    rv.addWord (rv.signed 32 x) (2^64-d) = sx 32 (x-d) := by
  dsimp only [rv]
  unfold addw
  congr 1
  have old := low small
  omega

private theorem pair_ok {p first offset : Nat}
    (room : p+12 ≤ 2^64) (a : first < 2^32) (d : offset < 2^32) :
    (replaceTrace rv p (sx 32 offset)).matches (replacePair p first offset) (sx 32 offset) := by
  have base : add p 0 = p := Nat.mod_eq_of_lt (by omega : p+0 < 2^64)
  have next : add p 4 = p+4 := Nat.mod_eq_of_lt (by omega : p+4 < 2^64)
  simp only [replaceTrace, replacePair, rv, Trace.matches, Trace.reaches, base, next, low a,
    low d, true_and]
  exact ⟨a, trivial⟩

private theorem push_ok {p offset : Nat} {r : Recent} (room : p+12 ≤ 2^64)
    (a : r.first < 2^32) (b : r.second < 2^32) (d : offset < 2^32) :
    (pushTrace rv p (sx 32 offset)).matches (push p r offset) (sx 32 offset) := by
  refine ⟨rfl, Nat.mod_eq_of_lt (by omega), b, rfl, Nat.mod_eq_of_lt (by omega),
    low b, pair_ok room a d⟩

/-- Repeat selection depends on whether literals precede the match.
Subtracting three from a direct code can cross the sign bit. Reducing
a previous distance of one to zero leaves rejection to the caller. -/
theorem call_resolve (regs : Registers) (value : Offset) (noLit : Bool) (r : Recent)
    {p : Nat} (room : p+12 ≤ 2^64) (small : value.val < 2^32) (positive : 0 < r.first)
    (recent : r.first < 2^32 ∧ r.second < 2^32 ∧ r.third < 2^32) :
    (call3 resolveOffsetBytes 18 (sx 32 value.val) noLit.toNat p regs).matches
      (events p value noLit r) (sx 32 (resolve value noLit r).first) := by
  rw [call3, run_offset]
  change (selectTrace rv p (sx 32 value.val) noLit.toNat).matches _ _
  obtain ⟨a, b, c⟩ := recent
  have base : add p 0 = p := Nat.mod_eq_of_lt (by omega : p+0 < 2^64)
  have addr {j : Nat} (hj : j ≤ 8) : add (add p j) 0 = p+j := by
    rw [show add p j = p+j from Nat.mod_eq_of_lt (by omega : p+j < 2^64)]
    exact Nat.mod_eq_of_lt (by omega : p+j+0 < 2^64)
  rcases value with ⟨v, pos⟩
  change v < 2^32 at small
  by_cases direct : 3 < v
  · have high : rv.plus 0 3 < sx 32 v := by
      change 3 < sx 32 v
      unfold sx
      split <;> omega
    have distance : (resolve ⟨v,pos⟩ noLit r).first = v-3 := by
      simp [resolve, RestrictedC.resolveProgram, RestrictedC.OffsetProgram.eval,
        RestrictedC.OffsetProgram.index, Nat.not_le.mpr direct]
    simp only [selectTrace, events, if_pos high, if_pos direct, distance]
    have step := subtract (d := 3) small (by omega)
    rw [show rv.signed 32 v = sx 32 v from rfl] at step
    rw [step]
    exact push_ok room a b (by omega)
  have repeatCode : v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases repeatCode with rfl | rfl | rfl
  all_goals
    cases noLit <;> simp (config := { decide := true }) only [selectTrace, events]
  · exact ⟨rfl, base, a, rfl⟩
  · exact ⟨rfl, addr (by decide : 4 ≤ 8), b, pair_ok room a b⟩
  · exact ⟨rfl, addr (by decide : 4 ≤ 8), b, pair_ok room a b⟩
  · exact ⟨rfl, addr (by decide : 8 ≤ 8), c, push_ok room a b c⟩
  · exact ⟨rfl, addr (by decide : 8 ≤ 8), c, push_ok room a b c⟩
  · refine ⟨rfl, base, a, ?_⟩
    dsimp only
    rw [subtract (d := 1) a positive]
    exact push_ok room a b (by omega)

end RegScript.RVOffset
