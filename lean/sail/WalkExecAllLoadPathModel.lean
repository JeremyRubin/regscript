import WalkExecAllLoadPathPlan
import WalkExecAllOrdinaryFields

/-! The linked walker checks the descriptor before the callback. The
  abstract machine reads the authenticated path first. Failure in
  either order rejects, and both successful paths charge the actual
  byte count and install exactly the siblings, starting at slot zero. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

variable {e : Main} {lengths storage slots start policy take reader writer cell ext word : Nat}
  {site : BatchId.Site} {sites : BaseSites} {defs : List Routine}
  {ctx : Extensions.TxGet.Context} {host : ReleaseMachine.Host}
  {k : Scope} {pos cursor fuel : Nat} {b : UInt8} {args rest : Bytes} {work : Work}
  {calls : UInt32} {w t u : Registers} {a m z : RAM} {s : Cpu} {st : State}

open ExtensionOp.LoadPath Extensions.TapPath

theorem loadPathFields (read : Extensions.Opcode.loadPath.frame (b.toNat%16) (args++rest) =
    some (.op args rest)) : ∃ id sel, args = [id,sel] := by
  have size := fixedWidth (n := 2) (tail := args++rest) (args := args) (rest := rest) read
  match args with
  | [id,sel] => exact ⟨id,sel,rfl⟩
  | [] | [_] | _::_::_::_ => simp at size

variable {id sel : UInt8} {d : ReleaseDirectory.Bank} {index : UInt64}

theorem PathRow.shape_eq (row : PathRow e st m id lengths storage d)
    (cells : Cells e lengths storage st m) {bank : ReleaseMachine.Bank}
    (found : st.banks[id.toNat]? = some bank) :
    (fixed32 bank ∧ 128 ≤ bank.shape.capacity) ↔ shape d := by
  have zero := row.fixed cells
  obtain ⟨other, first, eq, data, _⟩ := row
  rw [found] at eq
  cases eq
  by_cases width : d.width = 32
  · simp [fixed32, data.shape, PushOp.fixedWidth, zero width, width, shape]
  simp [fixed32, data.shape, width, shape]

def PathAgreement (st : State) (id : UInt8) (d : ReleaseDirectory.Bank)
    (callback : Option Bytes) (out : Option State) : Option Bytes → Prop
  | none => out = none
  | some xs => ∃ bank, ∃ p : Extensions.TxGet.AuthenticatedPath,
      st.banks[id.toNat]? = some bank ∧ shape d ∧ callback = some xs ∧
      xs = p.siblings.flatten ∧ VM.units xs.length ≤ st.remaining ∧
      out = some {st with banks := st.banks.set id.toNat {bank with values := p.siblings}
                          remaining := st.remaining - VM.units xs.length}

theorem loadPathModel (tx : Link.Transaction) (host : ReleaseMachine.Host)
    (ords : List Nat) (pos : Nat) (id sel : UInt8) (st : State) (work : Work)
    (cells : Cells e lengths storage st m)
    (balance : work.remaining.toNat = st.remaining)
    (row : id.toNat < st.banks.length → PathRow e st m id lengths storage d) :
    let out := (Extensions.services tx.context host).ordinary ords pos 0xcf [id,sel] st
    match number st ords.head? sel with
    | none => out = none
    | some index => PathAgreement st id d (tx.value 256 index.toNat) out
        (result tx id st.banks.length index.toNat d work) := by
  change (let out := ReleaseMachine.framed (do
    let bank ← Extensions.region
    let i ← ReleaseWords.readNumber (ReleaseMachine.effects ords.head?)
    loadPath tx.context bank i.toNat) [id,sel] st
    match number st ords.head? sel with
    | none => out = none
    | some index => PathAgreement st id d (tx.value 256 index.toNat) out
        (result tx id st.banks.length index.toNat d work))
  simp only [ReleaseMachine.framed, StateT.run, Extensions.region, ReleaseMachine.codeByte,
    bind, StateT.bind, pure, Option.bind_some, guard, result, balance, Link.Transaction.path]
  by_cases valid : id.toNat < 64
  · simp only [valid, ↓reduceIte, StateT.pure, pure, Option.bind_some, number.read st]
    cases selected : number st ords.head? sel with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Option.bind_some, loadPath, ReleaseMachine.bank,
        ReleaseMachine.debit, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift,
        StateT.lift, guard, pure]
      cases input : tx.context.path x.toNat with
      | none =>
        by_cases ok : id.toNat < st.banks.length ∧ shape d <;>
          simp only [ok, ↓reduceIte] <;> rfl
      | some p =>
        have bytes := (copy_bound p).1
        simp only [Option.map_some, Option.bind_some, bytes]
        by_cases inside : id.toNat < st.banks.length
        · obtain ⟨bank, _, found, _⟩ := row inside
          simp only [found, inside, true_and, Option.bind_some, (row inside).shape_eq cells found]
          by_cases legal : shape d
          · simp only [legal, ↓reduceIte, StateT.pure, pure, Option.bind_some]
            by_cases enough : VM.units (32*p.siblings.length) ≤ st.remaining
            · simp only [enough, ↓reduceIte, Option.bind_some]
              exact ⟨bank, p, found, legal, rfl, rfl, by rw [bytes]; exact enough,
                by rw [bytes, cells.clean]; rfl⟩
            simp only [enough, ↓reduceIte]
            rfl
          simp only [legal, ↓reduceIte]
          rfl
        simp only [inside, false_and, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt inside)]
        rfl
  have outside : ¬ id.toNat < st.banks.length := by have := cells.rows.limit; omega
  cases number st ords.head? sel <;> simp only [valid, outside, false_and, ↓reduceIte] <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
