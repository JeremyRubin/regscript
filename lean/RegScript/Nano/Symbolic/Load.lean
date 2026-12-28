import RegScript.Nano.Symbolic.Compact
import RegScript.ReleasePolicy

namespace RegScript.NanoBase.Symbolic.Frame
open Std.Tactic.BVDecide ShaMessage

variable {env : BVExpr.Assignment} {ctx : VM.Context}

def choose (p : Predicate) (yes no : Handler) : Handler :=
  fun args s => .split p (yes args s) (no args s)

theorem choose_eq (p : Predicate) {test : Prop} [Decidable test]
    {yes no : Handler} {op : ReleaseMachine.Op Unit}
    (eq : p.eval env = true ↔ test)
    (hit : test → Correct env ctx yes op)
    (miss : ¬test → Correct env ctx no op) :
    Correct env ctx (choose p yes no) op := by
  intro args s t h
  simp only [choose, Paths.eval, eq]
  split
  · exact hit (by assumption) args s t h
  · exact miss (by assumption) args s t h

def below (x : BVExpr 64) (limit : Nat) : Predicate :=
  .literal (.bin x .ult (.const (BitVec.ofNat 64 limit)))

theorem below_eq (x : BVExpr 64) (limit : Nat) (fit : limit < 2^64) :
    (below x limit).eval env = true ↔ (value64 env x).toNat < limit := by
  change (x.eval env).ult (BitVec.ofNat 64 limit) = true ↔ _
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  rfl

def load32 (dst : Nat) : Handler :=
  charge 1 (stream 4 fun v => writeWord dst (number v.reverse))

theorem load32_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (load32 dst)
      (ReleaseWords.boundary (ReleaseMachine.effects os.head?) 0x2a dst) := by
  simp only [load32, ReleaseWords.boundary, ReleaseMachine.effects]
  apply charge_eq
  apply stream_eq
  intro v
  have result := writeWord_eq (env := env) (ctx := ctx) dst (number v.reverse)
  rw [number_eq, CSource.ReleaseArithmetic.word_mod, readValue, List.map_reverse] at result
  exact result

def loadCompact (dst : Nat) : Handler :=
  compactStream fun x =>
    choose (below x (2^32)) (charge 1 (writeWord dst x)) (charge 2 (writeWord dst x))

theorem loadCompact_eq (os : List Nat) (dst : Nat) :
    Correct env ctx (loadCompact dst)
      (ReleaseWords.boundary (ReleaseMachine.effects os.head?) 0x2b dst) := by
  simp only [loadCompact, ReleaseWords.boundary, ReleaseMachine.effects]
  apply compactStream_eq
  intro x
  have cmp : (below x (2^32)).eval env = true ↔ value64 env x ≤ 4294967295 := by
    rw [below_eq _ _ (by decide), UInt64.le_iff_toNat_le]
    change _ ↔ _ ≤ 4294967295
    omega
  apply choose_eq _ cmp
  · intro h
    rw [if_pos h]
    exact charge_eq _ (writeWord_eq dst x)
  · intro h
    rw [if_neg h]
    exact charge_eq _ (writeWord_eq dst x)

end RegScript.NanoBase.Symbolic.Frame
