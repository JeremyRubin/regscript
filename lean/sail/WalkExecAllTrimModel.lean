import WalkExecAllArithModel
import WalkExecAllOrdinaryFields
import WalkExecAllBankIndices
import ExecExtensionTrim

/-! TRIM ALL and an explicit pair of counts both retain a consecutive
  interval. The physical index of every surviving value is unchanged,
  and an empty result resets the front to zero. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ExtensionOp.Trim

theorem trimFields {b : UInt8} {args rest : Bytes}
    (read : Extensions.Opcode.trim.frame (b.toNat%16) (args++rest) = some (.op args rest)) :
    ∃ region left right, args = region :: suffix region left right [] := by
  cases args with
  | nil =>
    cases rest with
    | nil => contradiction
    | cons region rest =>
      have size := fixedWidth (n := if region &&& 128 = 0 then 3 else 1)
        (tail := region::rest) (args := []) (rest := region::rest) read
      split at size <;> contradiction
  | cons region tail =>
    have size := fixedWidth (n := if region &&& 128 = 0 then 3 else 1)
      (tail := (region::tail)++rest) (args := region::tail) (rest := rest) read
    rw [List.length_cons] at size
    split at size
    · rename_i explicit
      match tail with
      | [a,b] => exact ⟨region,a,b,by simp [suffix,explicit]⟩
      | [] | [_] | _::_::_::_ => simp at size
    rename_i all
    have empty := List.length_eq_zero_iff.mp (show tail.length = 0 by omega)
    exact ⟨region,0,0,by simp [suffix,all,empty]⟩

theorem BankIndices.trim {old : List Bytes} {first cap front back : Nat}
    (head : first < cap) (fits : old.length ≤ cap)
    (valid : front ≤ old.length ∧ back ≤ old.length-front) :
    let next := keptStart first cap front (old.length-front-back)
    let values := (old.drop front).take (old.length-front-back)
    next < cap ∧ values.length ≤ cap ∧ BankIndices old values first next cap .none := by
  have step : Deque.index first front cap < cap := by unfold Deque.index; split <;> omega
  refine ⟨by unfold keptStart; split <;> omega,
    by simp only [List.length_take, List.length_drop]; omega, ?_⟩
  intro j xs found
  have live := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_take, List.length_drop] at live
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at found
  refine .inr ⟨by simp [BankChanges.none], front+j, found, ?_⟩
  rw [keptStart, if_neg (by omega)]
  unfold Deque.index at *
  repeat' first | omega | split

def TrimAgreement (st : State) (id first cap : Nat) (result : Option State) :
    Option (Nat × Nat) → Prop
  | none => result = none
  | some (next, count) => ∃ bank values, st.banks[id]? = some bank ∧
      count = values.length ∧ (next < cap ∧ values.length ≤ cap ∧
      BankIndices bank.values values first next cap .none) ∧
      result = some {st with banks := st.banks.set id {bank with values}}

theorem trimModel (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host)
    (ords : List Nat) (pos : Nat) (region sel last : UInt8) (st : State)
    (first cap count : Nat) (clean : st.code = [])
    (row : (region &&& 63).toNat < st.banks.length →
      ∃ bank, st.banks[(region &&& 63).toNat]? = some bank ∧
        first < cap ∧ count = bank.values.length ∧ count ≤ cap) :
    TrimAgreement st (region &&& 63).toNat first cap
      ((Extensions.services ctx host).ordinary ords pos 0x5f
        (region::suffix region sel last []) st)
      (effect (SourceOp.value st.registers st.banks ords.head?) region sel last
        st.banks.length first cap count) := by
  let id := (region &&& 63).toNat
  change TrimAgreement st id first cap
    (ReleaseMachine.framed (Extensions.Trim.trim ords.head?)
      (region::suffix region sel last []) st) _
  simp only [ReleaseMachine.framed, StateT.run, Extensions.Trim.trim, ReleaseMachine.codeByte,
    ReleaseMachine.bank, bind, StateT.bind, pure, Option.bind_some, guard, effect, bankResult]
  by_cases valid : region &&& 64 = 0
  · simp only [valid, ↓reduceIte, StateT.pure, pure, Option.bind_some]
    by_cases inside : id < st.banks.length
    · obtain ⟨bank, found, head, rfl, fits⟩ := row inside
      unfold id at inside
      simp only [found, inside, ↓reduceIte, Option.bind_some]
      by_cases all : region &&& 128 ≠ 0
      · rw [answer.all all]
        refine ⟨bank, [], found, rfl, ⟨by omega, by simp, by simp [BankIndices]⟩, ?_⟩
        simp only [suffix, if_pos all, ↓reduceIte, show (region &&& 128 != 0) = true by simp [all]]
        rw [clean]
        rfl
      have explicit : region &&& 128 = 0 := Classical.byContradiction all
      simp only [suffix, answer, ne_eq, not_true_eq_false, explicit, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, operands, StateT.bind, number.read st, bind, show ExtensionOp.number
          (SourceOp.value st.registers st.banks ords.head?) = number st ords.head? from rfl]
      cases left : number st ords.head? sel with
      | none => rfl
      | some x =>
        simp only [Option.bind_some, Option.map_some, number.read st]
        cases right : number st ords.head? last with
        | none => rfl
        | some y =>
          simp only [Option.bind_some, Option.map_some, checked, Extensions.Trim.trimmed, guard]
          split
          · rename_i validCounts
            refine ⟨bank, (bank.values.drop x.toNat).take (bank.values.length-x.toNat-y.toNat),
              found, by simp only [List.length_take, List.length_drop]; omega,
              BankIndices.trim head fits validCounts, ?_⟩
            rw [clean]
            rfl
          rfl
    have absent := List.getElem?_eq_none (show st.banks.length ≤ (region &&& 63).toNat by omega)
    unfold id at inside
    simp only [absent, inside, ↓reduceIte]
    rfl
  simp only [valid, ↓reduceIte]
  rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
