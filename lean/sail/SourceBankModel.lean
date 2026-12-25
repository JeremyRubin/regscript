import SourceImmediate

/-! Ages zero through five and mode six count back from the newest
  value. Mode seven counts from the oldest. Check both directions
  and every rejection against the release source operation. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {workspace index width dirty shadow : Nat}
variable {id mode count age first capacity stride lengths arena forward offset : Nat}
  {ord : Option Nat} {bank : ReleaseMachine.Bank} {st : ReleaseMachine.State}

def bankId (sel : UInt8) := (sel.toNat-64)/8
def bankMode (sel : UInt8) := sel.toNat%8
def requested (mode : Nat) (ord : Option Nat) := if mode ≤ 5 then some mode else ord

def position (mode count i : Nat) :=
  if mode = 7 then i else count - 1 - i

def bankValue (banks : List ReleaseMachine.Bank) (ord : Option Nat) (sel : UInt8) :=
  (requested (bankMode sel) ord).bind fun i =>
    banks[bankId sel]?.bind fun b =>
      if i < b.values.length then b.values[position (bankMode sel) b.values.length i]?
      else none

private theorem peek (st : ReleaseMachine.State) (id age : Nat) :
    ReleaseMachine.peek id age st = (st.banks[id]?.bind fun b =>
      BankStorage.peek b.values age).map (fun xs => (xs, st)) := by
  simp only [ReleaseMachine.peek, ReleaseMachine.bank, bind, StateT.bind]
  cases st.banks[id]? with
  | none => rfl
  | some b =>
    change (liftM (BankStorage.peek b.values age) : ReleaseMachine.Op _) st =
      (BankStorage.peek b.values age).map _
    cases BankStorage.peek b.values age <;> rfl

private theorem fixed (xs : List (List UInt8)) (i : Nat) :
    BankStorage.peek xs i =
      if i < xs.length then xs[xs.length - 1 - i]? else none := by
  unfold BankStorage.peek
  split
  · rename_i live
    rw [List.getElem?_reverse live]
  exact List.getElem?_eq_none (by rw [List.length_reverse]; omega)

private theorem active (b : ReleaseMachine.Bank) (i mode : Nat) (h : 5 < mode) (bound : mode < 8) :
    (if i < b.values.length then
      BankStorage.peek b.values (if mode = 6 then i else b.values.length - 1 - i) else none) =
    if i < b.values.length then b.values[position mode b.values.length i]? else none := by
  split
  · rcases (show mode = 6 ∨ mode = 7 by omega) with rfl | rfl
    · simp [fixed, position, *]
    rw [if_neg (by decide), fixed, if_pos (by omega), position, if_pos rfl]
    congr 1
    omega
  rfl

theorem bankValue.release (lo : 64 ≤ sel.toNat) (hi : sel.toNat < 128) :
    ReleaseMachine.source ord sel st =
      (bankValue st.banks ord sel).map (fun xs => (xs, st)) := by
  unfold ReleaseMachine.source
  dsimp only
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    guard, if_pos ⟨lo,hi⟩]
  by_cases direct : bankMode sel ≤ 5
  · change (if bankMode sel ≤ 5 then ReleaseMachine.peek (bankId sel) (bankMode sel) else _) st = _
    rw [if_pos direct, peek, bankValue, requested, if_pos direct, Option.bind_some]
    simp only [fixed, position, if_neg (show bankMode sel ≠ 7 by omega)]
  rw [bankValue, requested, if_neg direct]
  have other : ¬ sel.toNat%8 ≤ 5 := direct
  simp only [if_neg other, bind, StateT.bind, pure, StateT.pure, Option.bind_some]
  cases ord with
  | none => rfl
  | some i =>
    have someOrd : (liftM (some i) : ReleaseMachine.Op Nat) st = some (i,st) := rfl
    simp only [someOrd, Option.bind_some, guard, show (sel.toNat-64)/8 = bankId sel from rfl,
      show sel.toNat%8 = bankMode sel from rfl]
    cases found : st.banks[bankId sel]? with
    | none =>
      rw [show ReleaseMachine.bank (bankId sel) st = none by simp [ReleaseMachine.bank, found]]
      rfl
    | some b =>
      rw [show ReleaseMachine.bank (bankId sel) st = some (b,st) by simp [ReleaseMachine.bank, found]]
      simp only [Option.bind_some]
      rw [← active b i _ (by omega) (by unfold bankMode; omega)]
      split
      · simp only [pure, StateT.pure, Option.bind_some, peek, found]
      rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
