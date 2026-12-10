import RegScript.NativeReceipt

namespace RegScript.Native.VerifyResult
open Host VM

/-- 0 clears the result, 1 publishes the initial budget, and 2 publishes
the execution counters. The C harness supplies the actual outcome tags. -/
@[export regscript_verify_publication]
def publication (admitted finalized : Bool) (scan execute : UInt8)
    (mainEmpty altEmpty consumed : Bool) : UInt8 :=
  if !admitted || !finalized then 0
  else if scan == 2 then 1
  else if scan == 1 && execute == 1 && mainEmpty && altEmpty && consumed then 2
  else 0

def receipt (kind : UInt8) (budget spent remaining : Nat) : Receipt :=
  match kind with
  | 1 => ⟨true, 0, budget⟩
  | 2 => ⟨true, spent, remaining⟩
  | _ => ⟨false, 0, 0⟩

private def finishExecution (budget : Nat) : Option Machine → Receipt
  | none => receipt (publication true true 1 0 false false false) budget 0 0
  | some st =>
    receipt (publication true true 1 1 st.stack.isEmpty st.alt.isEmpty st.stream.isEmpty)
      budget (budget - st.work) st.work

private theorem finishExecution_eq (budget : Nat) (out : Option Machine) :
    finishExecution budget out = Receipt.ofLeaf budget (out.bind VM.finish) := by
  cases out with
  | none => rfl
  | some st =>
    cases hs : st.stack.isEmpty <;> cases ha : st.alt.isEmpty <;> cases hw : st.stream.isEmpty <;>
      simp [finishExecution, publication, receipt, VM.finish, Receipt.ofLeaf, hs, ha, hw]

/-- Feed the native-shaped scanner and executor's actual outcomes to the
same publication function compiled into the public C wrapper check. -/
def fromWalks (auth : Envelope → Option Context) (witness : List Bytes) : Receipt :=
  let budget := workBudget (witnessSize witness)
  match admitEnvelope auth witness with
  | none => receipt (publication false false 0 0 false false false) budget 0 0
  | some (e, ctx) =>
    match Scan.classify e.program with
    | some .marker => receipt (publication true true 2 0 false false false) budget 0 0
    | some .complete => finishExecution budget
        (Execute.run ctx e.program ⟨0, e.program.length, [], []⟩ {stream := e.stream, work := budget})
    | _ => receipt (publication true true 0 0 false false false) budget 0 0

/-- For every transaction, including failed admission or scan, the C
wrapper oracle gives the specification receipt when fed the modeled walks. -/
theorem fromWalks_eq (tx : Tx) (idx : UInt32) (witness : List Bytes) :
    fromWalks (authenticate tx idx) witness =
      Receipt.ofLeaf (workBudget (witnessSize witness)) (Host.checkInput tx idx witness) := by
  rw [← verifyEnvelope_eq]
  unfold fromWalks verifyEnvelope
  cases h : admitEnvelope (authenticate tx idx) witness with
  | none => rfl
  | some pair =>
    obtain ⟨e, ctx⟩ := pair
    simp only [bind, Option.bind_some, Execute.evalLeaf]
    cases Scan.classify e.program with
    | none => rfl
    | some tag =>
      cases tag with
      | malformed | marker => rfl
      | complete => exact finishExecution_eq _ _

end RegScript.Native.VerifyResult
