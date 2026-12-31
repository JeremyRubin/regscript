import WalkExecAllTxGetFields

/-! The callback supplies the exact active selector result. The body
  pays the copy fee after dispatch and writes only a bounded value. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open CSource.Charge

variable {b field sel : UInt8} {args rest xs : Bytes} {work : Work} {st : State}

open ExtensionOp.TxGet

def txWrite (st : State) (b : UInt8) (xs : Bytes) :=
  writeValue {st with remaining := st.remaining - VM.units xs.length} b xs

private theorem liftTx {α : Type} (v : Option α) (s : State) :
    (liftM v : ReleaseMachine.Op α) s = v.map fun x => (x, s) := by
  cases v <;> rfl

private theorem txStore (ctx : Extensions.TxGet.Context) (f : Extensions.TxGet.Field)
    (st : State) (b : UInt8) (work : Work) (clean : st.code = [])
    (balance : work.remaining.toNat = st.remaining) :
    (do
      let (_, next) ← (do
        let (value,ticks) ← liftM (Extensions.TxGet.read ctx f)
        ReleaseMachine.debit (ticks - 1)
        ReleaseMachine.write (b.toNat%16) value : ReleaseMachine.Op Unit) {st with code := []}
      guard next.code.isEmpty
      return next) =
      ((Extensions.TxGet.select ctx f).bind (accept work)).bind (txWrite st b) := by
  simp only [bind,StateT.bind,liftTx,Extensions.TxGet.read]
  cases Extensions.TxGet.select ctx f with
  | none => rfl
  | some xs =>
    by_cases fits : xs.length ≤ 520
    · simp only [guard, fits, ↓reduceIte, accept, Nat.not_lt.mpr fits, Option.bind_some,
        pure, Option.map_some, ReleaseMachine.debit, balance,
        show 1+VM.units xs.length-1 = VM.units xs.length by omega]
      by_cases paid : VM.units xs.length ≤ st.remaining
      · simp only [paid, ↓reduceIte, Option.bind_some]
        let pay := {st with remaining := st.remaining-VM.units xs.length}
        have same : {pay with code := []} = pay := by unfold pay; rw [← clean]
        have write := writeValue.store pay b xs fits
        exact write.trans (congrArg (fun x => writeValue x b xs) same)
      simp only [paid, ↓reduceIte]
      rfl
    simp only [guard, Option.bind_some, fits, ↓reduceIte, accept, Nat.lt_of_not_le fits]
    rfl

private theorem selectedTx (family : b.toNat / 16 = 11) (tail : Bytes) :
    Extensions.opcode b (0x30::tail) = some .txGet := by
  have eq : Extensions.opcode b [0x30] = some .txGet :=
    (show ∀ i : Fin 256, i.val / 16 = 11 → Extensions.opcode (UInt8.ofFin i) [0x30] = some .txGet by
      decide +kernel) b.toFin family
  rw [← eq]
  unfold Extensions.opcode
  simp only [family, ↓reduceIte, List.head?_cons]

theorem txModel (tx : Link.Transaction) (host : ReleaseMachine.Host) (ords : List Nat)
    (pos : Nat) (b field sel : UInt8) (st : State) (work : Work)
    (family : b.toNat/16 = 11) (known : field.toNat ≤ 14) (clean : st.code = [])
    (balance : work.remaining.toNat = st.remaining) :
    (Extensions.services tx.context host).ordinary ords pos b
      (0x30::field::suffix field.toNat sel []) st =
    (result tx (SourceOp.value st.registers st.banks ords.head?) field.toNat sel work).bind
      (txWrite st b) := by
  have shape := txShape field
  simp only [Extensions.services, selectedTx family, ReleaseMachine.framed, StateT.run,
    Extensions.Opcode.perform, Extensions.txGet, ReleaseMachine.codeByte, bind, StateT.bind,
    liftTx, pure, Option.bind_some, result, operand]
  cases q : Extensions.query field with
  | none =>
    rw [q] at shape
    exact (Nat.not_lt.mpr known shape).elim
  | some request =>
    rw [q] at shape
    have below : field.toNat < 15 := by omega
    have ne : field.toNat ≠ 256 := by omega
    cases request with
    | direct f =>
      change indexFlag field.toNat = 0 ∧ field.toNat ≤ 14 at shape
      simp only [shape.1, ↓reduceIte, suffix, Option.map_some, Option.bind_some,
        payload, Link.Transaction.value, ne, below, guard, show field.toNat.toUInt8 = field by simp, q, bind, pure]
      exact txStore tx.context f st b work clean balance
    | indexed f =>
      change indexFlag field.toNat = 1 ∧ field.toNat ≤ 14 at shape
      simp only [shape.1, Nat.one_ne_zero, ↓reduceIte, suffix, Option.map_some, Option.bind_some,
        StateT.pure, StateT.bind, number.read st, bind, show ExtensionOp.number
          (SourceOp.value st.registers st.banks ords.head?) = number st ords.head? from rfl]
      cases number st ords.head? sel with
      | none => rfl
      | some i =>
        simp only [Option.map_some, Option.bind_some, payload, Link.Transaction.value, ne, below,
          guard, show field.toNat.toUInt8 = field by simp, q, ↓reduceIte, bind, pure]
        exact txStore tx.context (f i.toNat) st b work clean balance

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
