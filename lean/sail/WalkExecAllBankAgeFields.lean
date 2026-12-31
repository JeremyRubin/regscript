import WalkExecAllBankFields
import ExecBankAgeRelative

/-! Recover the exact age operand and untouched suffix from preflight. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace BankSemantics

open ReleaseControl

inductive AgeFields (bindings : Bytes) (id : Nat) : Bytes → Option BankAge → Bytes → Prop
  | short {tag : UInt8} {rest : Bytes}
      (small : tag.toNat < 64) : AgeFields bindings id (tag::rest) (some (.indexed tag 0)) rest
  | other {tag : UInt8} {rest : Bytes}
      (wide : 64 ≤ tag.toNat) (single : ¬ (240 ≤ tag.toNat ∧ tag.toNat ≤ 247))
      (word : tag.toNat ≠ 255) (cursor : tag.toNat ≠ 248) :
      AgeFields bindings id (tag::rest) (some (.indexed tag 0)) rest
  | upper {tag top : UInt8} {rest : Bytes}
      (wide : 240 ≤ tag.toNat ∧ tag.toNat ≤ 247) :
      AgeFields bindings id (tag::top::rest) (some (.indexed tag top.toNat)) rest
  | word {bs rest : Bytes} {n : Nat}
      (read : ReleaseBatch.u32 bs = some (n, rest)) :
      AgeFields bindings id (255::bs) (some (.indexed 255 n)) rest
  | cursor {bs tail rest : Bytes} {selector n : Nat}
      (first : ReleaseBatch.u32 bs = some (selector, tail))
      (second : ReleaseBatch.u32 tail = some (n, rest))
      (nz : selector ≠ 0) (bound : bindings[(selector-1)/2]? = some id.toUInt8) :
      AgeFields bindings id (248::bs) (some (.cursor selector n)) rest

theorem ageFields {bindings tail rest : Bytes} {dst kind id : Nat} {age : Option BankAge}
    (indexed : kind = 166 ∨ kind = 160 ∨ 64 ≤ kind ∧ kind < 80)
    (read : bankBody bindings dst kind id tail ReleaseBatch.u32 =
      some (.special (.bank dst kind id age) rest)) :
    AgeFields bindings id tail age rest := by
  have yes : kind/16 = 4 ∨ kind = 160 ∨ kind = 166 := by omega
  simp only [bankBody, Bool.or_eq_true, decide_eq_true_eq, yes, ↓reduceIte] at read
  cases tail with
  | nil => contradiction
  | cons tag bs =>
    simp only [bind, pure, Option.bind] at read
    split at read
    · rename_i wide
      cases bs <;> cases read
      exact .upper wide
    rename_i single
    split at read
    · subst tag
      cases x : ReleaseBatch.u32 bs with
      | none => simp [x] at read
      | some pair =>
        obtain ⟨selector, more⟩ := pair
        rw [x] at read
        cases y : ReleaseBatch.u32 more with
        | none => simp [y] at read
        | some pair =>
          obtain ⟨n, after⟩ := pair
          simp only [y, guard] at read
          split at read <;> cases read
          rename_i choice
          split at choice
          · rename_i ok; exact .cursor x y ok.1 ok.2
          contradiction
    rename_i noCursor
    split at read
    · subst tag
      cases x : ReleaseBatch.u32 bs with
      | none => simp [x] at read
      | some pair =>
        obtain ⟨n, after⟩ := pair
        rw [x] at read
        cases read
        exact .word x
    rename_i noWord
    cases read
    by_cases short : tag.toNat < 64
    · exact .short short
    exact .other (by omega) single
      (fun eq => noWord (UInt8.toNat_inj.mp eq)) (fun eq => noCursor (UInt8.toNat_inj.mp eq))

def plainAge (ord : Option Nat) (tag : UInt8) (extra : Nat) (st : State) : Option Nat :=
  if tag.toNat < 64 then some tag.toNat
  else if 240 ≤ tag.toNat ∧ tag.toNat ≤ 247 then some (64+(tag.toNat-240)+8*extra.toUInt8.toNat)
  else if tag.toNat = 255 then some extra
  else if reg : 192 ≤ tag.toNat ∧ tag.toNat < 207 then
    let xs := st.registers ⟨tag.toNat-192,by omega⟩
    if xs.length = 8 then some (VM.unsigned xs.reverse) else none
  else BankOp.Age.relative tag.toNat ord

theorem plainAge.release (ord : Option Nat) (tag : UInt8) (extra : Nat) (st : State) :
    ReleaseMachine.bankAge ord tag extra st = (plainAge ord tag extra st).map fun x => (x, st) := by
  simp only [ReleaseMachine.bankAge, plainAge]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  · have small : tag.toNat-192 < 15 := by omega
    have source : ReleaseMachine.source ord (tag.toNat-192).toUInt8 st =
        some (st.registers ⟨tag.toNat-192,small⟩, st) := by
      rw [SourceOp.value.release]
      simp [SourceOp.value, UInt8.toNat_ofNat_of_lt' (show tag.toNat-192 < 256 by omega), small]
    simp only [bind, StateT.bind, source, Option.bind_some, guard]
    split <;> rfl
  cases ord with
  | none => rfl
  | some i =>
    simp only [BankOp.Age.relative, bind, StateT.bind, Option.bind, guard,
      show (liftM (some i) : ReleaseMachine.Op Nat) st = some (i,st) from rfl]
    split <;> try rfl
    split <;> split <;> rfl

theorem body_indexed {op : Nat} (mode : op = 0 ∨ op = 6) (ord : Option Nat) (b : UInt8)
    (id : Nat) (age : Option BankAge) (st : State) (dst : b.toNat%16 < 15)
    (bank : ReleaseMachine.Bank) :
    body ord b op id age st dst bank =
    addressed ord b id (decide (op = 6)) age dst st := by
  rcases mode with rfl | rfl <;> rfl

theorem addressed_indexed (ord : Option Nat) (b : UInt8) (id : Nat) (replace : Bool)
    (tag : UInt8) (extra : Nat) (dst : b.toNat%16 < 15) (st : State) :
    addressed ord b id replace (some (.indexed tag extra)) dst st =
      (plainAge ord tag extra st).bind (fun x => indexed b id replace dst x st) := by
  simp only [addressed, Option.bind_some, ReleaseMachine.resolveAge, plainAge.release]
  cases plainAge ord tag extra st <;> rfl

end BankSemantics

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
