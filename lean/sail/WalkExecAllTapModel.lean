import WalkExecAllTapResult

/-! Resolve the node and depth independently of the bank read, then
  spend and update the ring before the single destination write. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

open ReleaseBatch ReleaseControl Verifier CSource.Charge

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000

open Extensions.TapPath

private theorem tapSize (node : Bytes) (width : node.length = 32) (xs : List Bytes) :
    (xs.foldl parent node).length = 32 := by
  induction xs generalizing node with
  | nil => exact width
  | cons x xs ih => exact ih _ (ExtensionOp.Tap.parent.size node x)

private theorem selectedTap {b : UInt8} (family : b.toNat / 16 = 11) (tail : Bytes) :
    Extensions.opcode b (0x32::tail) = some .tapBranch := by
  have eq : Extensions.opcode b [0x32] = some .tapBranch :=
    (show ∀ i : Fin 256, i.val / 16 = 11 → Extensions.opcode (UInt8.ofFin i) [0x32] = some .tapBranch by
      decide +kernel) b.toFin family
  rw [← eq]
  unfold Extensions.opcode
  simp only [family, ↓reduceIte, List.head?_cons]

theorem tapModel (ctx : Extensions.TxGet.Context) (host : ReleaseMachine.Host) (ords : List Nat)
    (pos : Nat) (b src id sel : UInt8) (st : State)
    (family : b.toNat/16 = 11) (dst : b.toNat%16 < 15) (clean : st.code = [])
    (limit : st.banks.length ≤ 64) :
    (Extensions.services ctx host).ordinary ords pos b [0x32,src,id,sel] st = (do
      let (node,depth) ← (do
        let node ← SourceOp.value st.registers st.banks ords.head? src
        guard (node.length = 32)
        let n ← number st ords.head? sel
        return (node,n))
      let (bank,root) ← tapResult st id depth.toNat node
      writeValue (tapCommitted st id bank depth.toNat) b root) := by
  delta Extensions.services
  simp only [selectedTap family,
    show ∀ xs, Extensions.Opcode.tapBranch.operands xs = some xs from fun _ => rfl,
    ReleaseMachine.framed, StateT.run,
    Extensions.Opcode.perform, Extensions.region, ReleaseMachine.codeByte,
    bind, StateT.bind, pure, Option.bind_some, SourceOp.value.release, dst, ↓reduceDIte]
  cases SourceOp.value st.registers st.banks ords.head? src with
  | none => rfl
  | some node =>
    simp only [Option.map_some, Option.bind_some, guard]
    by_cases valid : id.toNat < 64
    · simp only [valid, ↓reduceIte, StateT.pure, pure, Option.bind_some, number.read st]
      cases number st ords.head? sel with
      | none => split <;> rfl
      | some depth =>
        simp only [Option.map_some, Option.bind_some, tapBranch, ReleaseMachine.bank,
          ReleaseMachine.debit, tapResult, bind, StateT.bind, guard, pure]
        cases st.banks[id.toNat]? with
        | none => split <;> rfl
        | some bank =>
          simp only [Option.bind_some]
          by_cases width : node.length = 32
          · simp only [width, true_and, ↓reduceIte, Option.bind_some]
            split
            · simp only [pure, StateT.pure, Option.bind_some]
              split
              · simp only [Option.bind_some]
                split
                · let next := tapCommitted st id bank depth.toNat
                  have same : {next with code := []} = next := by unfold next tapCommitted; rw [← clean]
                  have size := tapSize node width (bank.values.take depth.toNat)
                  have write := writeValue.store next b ((bank.values.take depth.toNat).foldl parent node)
                    (by rw [size]; decide)
                  exact write.trans (congrArg (fun x => writeValue x b ((bank.values.take depth.toNat).foldl parent node)) same)
                rfl
              rfl
            rfl
          simp only [width, false_and, and_false, ↓reduceIte]
          rfl
    have absent := List.getElem?_eq_none (show st.banks.length ≤ id.toNat by omega)
    simp only [tapResult, absent, valid, ↓reduceIte]
    cases number st ords.head? sel <;> split <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
