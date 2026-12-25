import ExecBankKind
import WalkExecAllConstantModel
import RegScript.ReleaseBankOps

/-! The short and extended encodings select the same eight bank operations.
  READ, POP and POPFRONT pass a priced value to the register writer.
  COUNT writes a word without a value charge. The other operations consume
  a register and finish by updating a bank. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

open ReleaseControl
open ReleaseMachine (Bank)

namespace BankSemantics

def updated (st : State) (id : Nat) (bank : Bank) (values : List Bytes) : State :=
  {st with banks := st.banks.set id {bank with values}}

def store (st : State) (id : Nat) (bank : Bank) (xs : Bytes) (values : Option (List Bytes)) :=
  if VM.units xs.length ≤ st.remaining then
    values.map (updated {st with remaining := st.remaining - VM.units xs.length} id bank)
  else none

def pop (st : State) (b : UInt8) (id : Nat) (bank : Bank) (oldest : Bool) : Option State :=
  (BankStorage.pop bank.values oldest).bind fun (xs, values) =>
    pricedWrite (updated st id bank values) b xs (VM.units xs.length)

def indexed (b : UInt8) (id : Nat) (replace : Bool) (dst : b.toNat%16 < 15)
    (age : Nat) (st : State) : Option State :=
  st.banks[id]?.bind fun bank =>
    if replace then
      let xs := st.registers ⟨b.toNat%16,dst⟩
      store st id bank xs
        (if age < bank.values.length ∧ bank.shape.accepts xs then
          some (bank.values.set (bank.values.length-1-age) xs) else none)
    else
      (BankStorage.peek bank.values age).bind fun xs => pricedWrite st b xs (VM.units xs.length)

def addressed (ord : Option Nat) (b : UInt8) (id : Nat) (replace : Bool)
    (arg : Option BankAge) (dst : b.toNat%16 < 15) (st : State) : Option State :=
  arg.bind fun field =>
    (ReleaseMachine.resolveAge ord field st).bind fun (distance, next) =>
      indexed b id replace dst distance next

def body (ord : Option Nat) (b : UInt8) (op id : Nat) (age : Option BankAge)
    (st : State) (dst : b.toNat%16 < 15) (bank : Bank) : Option State :=
  let xs := st.registers ⟨b.toNat%16,dst⟩
  match op with
  | 0 => addressed ord b id false age dst st
  | 1 | 2 => store st id bank xs (BankStorage.push bank.shape (op = 1) xs bank.values)
  | 3 | 4 => pop st b id bank (op = 4)
  | 5 => writeValue st b (ReleaseWords.word bank.values.length.toUInt32.toNat)
  | 6 => addressed ord b id true age dst st
  | 7 => store st id bank xs
      (if bank.values.length < bank.shape.capacity ∧ bank.shape.accepts xs then
        some (xs::bank.values) else none)
  | _ => none

def result (ord : Option Nat) (b : UInt8) (kind id : Nat) (age : Option BankAge)
    (st : State) (dst : b.toNat%16 < 15) : Option State :=
  let selected := bankId kind id
  st.banks[selected]?.bind (body ord b (opcode kind id) selected age st dst)

private theorem register (ord : Option Nat) (b : UInt8) (dst : b.toNat%16 < 15) (st : State) :
    ReleaseMachine.source ord (b.toNat%16).toUInt8 st =
      some (st.registers ⟨b.toNat%16,dst⟩, st) := by
  rw [SourceOp.value.release]
  simp [SourceOp.value, UInt8.toNat_ofNat_of_lt' (show b.toNat%16 < 256 by omega), dst]

private theorem write (st : State) (b : UInt8) (dst : b.toNat%16 < 15) (xs : Bytes) :
    (ReleaseMachine.write (b.toNat%16) xs st).map Prod.snd =
      if xs.length ≤ 520 then writeValue st b xs else none := by
  by_cases ok : xs.length ≤ 520 <;>
    simp [ReleaseMachine.write, writeValue, Nat.ne_of_lt dst, dst, ok, guard, failure, StateT.failure, pure,
      bind, StateT.bind] <;> rfl

private theorem priced (st : State) (b : UInt8) (dst : b.toNat%16 < 15) (xs : Bytes) :
    ((do
      ReleaseMachine.debit (VM.units xs.length)
      ReleaseMachine.write (b.toNat%16) xs : ReleaseMachine.Op Unit) st).map Prod.snd =
      pricedWrite st b xs (VM.units xs.length) := by
  unfold pricedWrite
  simp only [bind, StateT.bind, ReleaseMachine.debit]
  by_cases paid : VM.units xs.length ≤ st.remaining
  · rw [if_pos paid, Option.bind_some]
    exact (write _ b dst xs).trans (by rw [if_pos paid])
  simp [paid]

private theorem read (b : UInt8) (dst : b.toNat%16 < 15) (id distance : Nat) (st : State) :
    ((do
      let xs ← ReleaseMachine.readBank id distance
      ReleaseMachine.write (b.toNat%16) xs : ReleaseMachine.Op Unit) st).map Prod.snd =
      indexed b id false dst distance st := by
  simp only [ReleaseMachine.readBank, ReleaseMachine.peek, ReleaseMachine.bank, indexed,
    bind, StateT.bind, pure, StateT.pure]
  cases st.banks[id]? with
  | none => rfl
  | some bank =>
    simp only [Option.bind_some]
    cases BankStorage.peek bank.values distance with
    | none => rfl
    | some xs =>
      have lifted : (liftM (some xs) : ReleaseMachine.Op Bytes) st = some (xs,st) := rfl
      simp only [lifted, Option.bind_some, Bool.false_eq_true, ↓reduceIte]
      rw [← priced st b dst xs]
      simp only [bind, StateT.bind]
      cases ReleaseMachine.debit (VM.units xs.length) st <;> rfl

private theorem push (ord : Option Nat) (b : UInt8) (dst : b.toNat%16 < 15)
    (st : State) (id : Nat) {bank : Bank} (found : st.banks[id]? = some bank)
    (overwrite : Bool) :
    ((do
      let xs ← ReleaseMachine.source ord (b.toNat%16).toUInt8
      ReleaseMachine.debit (VM.units xs.length)
      ReleaseMachine.push id overwrite xs : ReleaseMachine.Op Unit) st).map Prod.snd =
      let xs := st.registers ⟨b.toNat%16,dst⟩
      store st id bank xs (BankStorage.push bank.shape overwrite xs bank.values) := by
  simp only [bind, StateT.bind, register ord b dst, Option.bind_some, ReleaseMachine.debit, store]
  split
  · simp only [Option.bind_some, ReleaseMachine.push, ReleaseMachine.bank, bind,
      pure, StateT.bind, found]
    cases BankStorage.push bank.shape overwrite (st.registers ⟨b.toNat%16,dst⟩) bank.values <;> rfl
  rfl

private theorem pushFront (ord : Option Nat) (b : UInt8) (dst : b.toNat%16 < 15)
    (st : State) (id : Nat) {bank : Bank} (found : st.banks[id]? = some bank) :
    ((do
      let xs ← ReleaseMachine.source ord (b.toNat%16).toUInt8
      ReleaseMachine.debit (VM.units xs.length)
      ReleaseMachine.pushFront id xs : ReleaseMachine.Op Unit) st).map Prod.snd =
      let xs := st.registers ⟨b.toNat%16,dst⟩
      store st id bank xs (if bank.values.length < bank.shape.capacity ∧ bank.shape.accepts xs
        then some (xs::bank.values) else none) := by
  simp only [bind, StateT.bind, register ord b dst, Option.bind_some, ReleaseMachine.debit, store]
  split
  · simp only [Option.bind_some, ReleaseMachine.pushFront, ReleaseMachine.bank,
      bind, pure, StateT.bind, found, guard]
    split <;> rfl
  rfl

private theorem popped (b : UInt8) (dst : b.toNat%16 < 15) (st : State) (id : Nat)
    {bank : Bank} (found : st.banks[id]? = some bank) (oldest : Bool) :
    ((do
      let xs ← ReleaseMachine.pop id oldest
      ReleaseMachine.debit (VM.units xs.length)
      ReleaseMachine.write (b.toNat%16) xs : ReleaseMachine.Op Unit) st).map Prod.snd =
      pop st b id bank oldest := by
  simp only [ReleaseMachine.pop, ReleaseMachine.bank, pop, found, bind, pure, StateT.bind,
    StateT.pure, Option.bind_some]
  cases BankStorage.pop bank.values oldest with
  | none => rfl
  | some result =>
    obtain ⟨xs, values⟩ := result
    exact priced (updated st id bank values) b dst xs

private theorem replace (ord : Option Nat) (b : UInt8) (dst : b.toNat%16 < 15)
    (id distance : Nat) (st : State) :
    ((do
      let xs ← ReleaseMachine.source ord (b.toNat%16).toUInt8
      ReleaseMachine.debit (VM.units xs.length)
      ReleaseMachine.replace id distance xs : ReleaseMachine.Op Unit) st).map Prod.snd =
      indexed b id true dst distance st := by
  simp only [bind, StateT.bind, register ord b dst, Option.bind_some, ReleaseMachine.debit,
    indexed, ↓reduceIte, store]
  split
  · simp only [Option.bind_some, ReleaseMachine.replace, ReleaseMachine.bank, bind, pure,
      StateT.bind, guard]
    cases st.banks[id]? with
    | none => rfl
    | some bank =>
      simp only [Option.bind_some]
      split <;> rfl
  cases st.banks[id]? <;> rfl

theorem release (ord : Option Nat) (b kind : UInt8) (id : Nat) (age : Option BankAge)
    (st : State) (dst : b.toNat%16 < 15) :
    (ReleaseMachine.bankOp ord (b.toNat%16) kind.toNat id age st).map Prod.snd =
      result ord b kind.toNat id age st dst := by
  have opEq : (if kind.toNat == 0xa2 && (id &&& 64) != 0 then 7 else
    if kind.toNat < 0xa0 then (kind.toNat-0x40)/16 else kind.toNat-0xa0) =
    opcode kind.toNat id := rfl
  have idEq : (if kind.toNat == 0xa2 && (id &&& 64) != 0 then id &&& 0xbf else id) =
    bankId kind.toNat id := rfl
  have lifted (field : BankAge) :
      (liftM (some field) : ReleaseMachine.Op BankAge) st = some (field,st) := rfl
  simp only [ReleaseMachine.bankOp, result, opEq, idEq, guard,
    if_pos dst, ReleaseMachine.bankCount, ReleaseMachine.bank, bind, StateT.bind,
    pure, StateT.pure, Option.bind_some]
  generalize opcode kind.toNat id = op
  generalize bankId kind.toNat id = selected
  cases found : st.banks[selected]? with
  | none => rfl
  | some bank =>
    simp only [Option.bind_some]
    match op with
    | 0 =>
      cases age with
      | none => rfl
      | some field =>
        simp only [body, addressed, bind, StateT.bind, lifted, Option.bind_some]
        cases ReleaseMachine.resolveAge ord field st with
        | none => rfl
        | some pair =>
          obtain ⟨distance,next⟩ := pair
          exact read b dst selected distance next
    | 1 => exact push ord b dst st selected found true
    | 2 => exact push ord b dst st selected found false
    | 3 => exact popped b dst st selected found false
    | 4 => exact popped b dst st selected found true
    | 5 =>
      have size (n : Nat) : (ReleaseWords.word n).length ≤ 520 := by
        simp [ReleaseWords.word, VM.bigEndian]
      exact (write st b dst _).trans (if_pos (size _))
    | 6 =>
      cases age with
      | none => rfl
      | some field =>
        simp only [body, addressed, bind, StateT.bind, lifted, Option.bind_some]
        cases ReleaseMachine.resolveAge ord field st with
        | none => rfl
        | some pair =>
          obtain ⟨distance,next⟩ := pair
          exact replace ord b dst selected distance next
    | 7 => exact pushFront ord b dst st selected found
    | _+8 => rfl

end BankSemantics

structure BankEffects (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (b kind : UInt8) (id : Nat) (age : Option BankAge) (st : State)
    (dst : b.toNat%16 < 15), effects.bank ords (b.toNat%16) kind.toNat id age st =
      BankSemantics.result ords.head? b kind.toNat id age st dst

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
