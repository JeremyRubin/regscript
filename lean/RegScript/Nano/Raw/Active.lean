import RegScript.Nano.Symbolic.Receipt
import RegScript.Nano.Symbolic.ReceiptBody
import RegScript.Nano.Admission.Auth
import RegScript.ActiveBase

namespace RegScript.NanoBase.RawSpend.Active
open Std.Tactic.BVDecide ReleaseHost Symbolic PooledEntry

/-- Resolve the actual physical item with the same raw-first choice as
the public transport. The commitment and declaration are checked by the
Nano circuits. Only the length of the signature stream is public. -/
private def authenticate (decode : Decoder) (spent : Host.Output)
    (n : Nat) (item control : Bytes) (annex : Option Bytes) : Option Envelope := do
  let 0xdb :: path := control | none
  guard (annex.all fun a => a.head? == some 0x50)
  guard (path.length % 32 == 0 && path.length ≤ 4096)
  let size := Host.witnessSize ([List.replicate n 0, item, control] ++ annex.toList)
  let p ← resolveWith decode (fun p => Auth.rawCommitment p path spent.script) item size
  let header ← HeaderFacts.evaluate p
  return ⟨p, [], Candidate.tapLeaf p, annex, size, header.declared⟩

private theorem commitment (p path script : Bytes) :
    Auth.rawCommitment p path script = CompiledMerkle.committed p path script := by
  simpa [Auth.rawCommitment] using CompiledMerkle.compute_eq
    p.toArray.toVector path.toArray.toVector script.toArray.toVector

private theorem authenticate_eq (decode : Decoder) (spent : Host.Output)
    (stream item control : Bytes) (annex : Option Bytes) :
    authenticateWith decode spent ([stream,item,control] ++ annex.toList) =
      (authenticate decode spent stream.length item control annex).map
        (fun e => {e with stream}) := by
  cases annex with
  | none =>
    cases control with
    | nil => rfl
    | cons tag path =>
      by_cases db : tag = 0xdb
      · subst tag
        simp only [authenticateWith, authenticateUsing, authenticate, List.reverse_cons, List.reverse_nil,
          Option.toList_none, List.append_nil, List.cons_append, List.nil_append, List.head?_cons,
          Option.all_none, commitment, CompiledMerkle.committed, HeaderFacts.evaluate_eq, Candidate.tapLeaf,
          Host.witnessSize, List.map_cons, List.length_replicate, Option.map_bind, Option.bind_map,
          Function.comp_def, bind, pure, Option.map_some, guard]
        simp
      · by_cases tag50 : tag = 0x50 <;> simp [authenticateWith, authenticateUsing, authenticate, db, tag50]
  | some a =>
    by_cases valid : a.head? == some 0x50
    · cases control with
      | nil => simp [authenticateWith, authenticateUsing, authenticate, valid]
      | cons tag path =>
        by_cases db : tag = 0xdb
        · subst tag
          simp only [authenticateWith, authenticateUsing, authenticate, List.reverse_cons, List.reverse_nil,
            Option.toList_some, List.cons_append, List.nil_append, valid, if_true,
            Option.all_some, commitment, CompiledMerkle.committed, HeaderFacts.evaluate_eq, Candidate.tapLeaf,
            Host.witnessSize, List.map_cons, List.length_replicate, Option.map_bind, Option.bind_map,
            Function.comp_def, bind, pure, Option.map_some, guard]
          simp
        · simp [authenticateWith, authenticateUsing, authenticate, valid, db]
    · simp [authenticateWith, authenticateUsing, authenticate, valid, guard, failure]
      split <;> rfl

private def initial (n : Nat) (program item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :=
  EntryProgram.initial ⟨List.replicate n 0,program,item.length,control,annex⟩ ticks

private theorem initial_eq (stream program item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    initial stream.length program item control annex ticks =
      EntryProgram.initial ⟨stream,program,item.length,control,annex⟩ ticks := by
  simp only [initial, EntryProgram.initial_eq, Input.admissible, Input.physical, List.length_replicate]
  rfl

/-- Admission uses the physical presentation and stream length alone. -/
def prepare (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : ReleaseHost.Paths tx)
    (n : Nat) (item control : Bytes) (annex : Option Bytes) (ticks : UInt32)
    (reject : α) (emit : Extensions.TxGet.Context → VM.Context → Bytes → Receipt → α) : α :=
  if h : idx.toNat < tx.inputs.length then
    let current := tx.inputs[idx.toNat]
    let txCtx : Extensions.TxGet.Context := ⟨tx, ⟨idx.toNat,h⟩, annex.isSome, paths⟩
    match authenticate decode current.spent n item control annex with
    | none => reject
    | some e =>
      match initial n e.program item control annex ticks with
      | none => reject
      | some entry =>
        let vm := context tx idx current e
        let vm := {vm with sighash := AllSighash.evaluate tx idx e.leaf e.annex}
        emit txCtx vm e.program entry
  else reject

/-- The program-specific scalar circuit has only the witness stream on
its variable pins. The compilation result is also defined for malformed
presentations, out-of-range input indices and insufficient allowances. -/
def expression (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : ReleaseHost.Paths tx)
    (n : Nat) (item control : Bytes) (annex : Option Bytes) (ticks : UInt32) : BVExpr 161 :=
  prepare decode tx idx paths n item control annex ticks (.const 0)
    (fun txCtx vm p => Symbolic.Receipt.circuit txCtx vm p n)

theorem expression_eq (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : ReleaseHost.Paths tx)
    (w : Vector UInt8 n) (item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    FinalReceipt.decode ((expression decode tx idx paths n item control annex ticks).eval
      (ShaMessage.assignment w)) =
    BaseMode.active decode tx idx ([w.toList,item,control] ++ annex.toList) paths ticks := by
  unfold expression prepare BaseMode.active BaseMode.activeComparing withInput
  by_cases h : idx.toNat < tx.inputs.length
  · simp only [dif_pos h, presentedUsing, List.getElem?_eq_getElem h, bind, Option.bind_some]
    have auth := authenticate_eq decode tx.inputs[idx.toNat].spent w.toList item control annex
    unfold authenticateWith at auth
    rw [auth]
    simp only [Vector.length_toList]
    cases chosen : authenticate decode tx.inputs[idx.toNat].spent n item control annex with
    | none => exact Symbolic.Receipt.decode_zero
    | some e =>
      simp only [Option.map_some, Option.bind_some, AllSighash.evaluate_eq, List.cons_append,
        List.nil_append, ← Pooled.run_eq]
      cases annex <;> simp only [Pooled.run, CSource.ReleasePublic.unpack, bind, Option.bind_some,
        Option.toList_none, Option.toList_some, Option.getD_some]
      all_goals
        rw [← initial_eq w.toList e.program item control]
        simp only [Vector.length_toList]
        split <;> rename_i paid <;> rw [paid]
        · exact Symbolic.Receipt.decode_zero
        · rw [Symbolic.Receipt.circuit_eq]
          simp only [Option.bind_some, pure, Option.getD_some, Option.map_eq_bind]
          rfl
  · simp only [dif_neg h, BVExpr.eval_const, Symbolic.Receipt.decode_zero]

/-- Every stream of the given length uses the same closed scalar program,
including on rejection. The output occupies 161 contiguous pins. -/
theorem program_eq (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : ReleaseHost.Paths tx)
    (w : Vector UInt8 n) (item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    let e := expression decode tx idx paths n item control annex ticks
    ∃ f, run (ReceiptBody.body n e) (ReceiptBody.input e w) = some f ∧
      FinalReceipt.decode (CandidateProbe.bits ((ReceiptBody.output n e).get f)) =
        BaseMode.active decode tx idx ([w.toList,item,control] ++ annex.toList) paths ticks := by
  obtain ⟨f, ran, out⟩ := ReceiptBody.body_eq
    (expression decode tx idx paths n item control annex ticks) w
  exact ⟨f, ran, (congrArg FinalReceipt.decode out).trans
    (expression_eq decode tx idx paths w item control annex ticks)⟩

def spend (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : ReleaseHost.Paths tx)
    (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) : Observation :=
  FinalReceipt.decode (ReceiptBody.execute
    (expression decode tx idx paths stream.length item control annex ticks) stream.toArray.toVector)

theorem spend_eq (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (paths : ReleaseHost.Paths tx)
    (stream item control : Bytes) (annex : Option Bytes) (ticks : UInt32) :
    spend decode tx idx paths stream item control annex ticks =
      BaseMode.active decode tx idx ([stream,item,control] ++ annex.toList) paths ticks := by
  simpa [spend, ReceiptBody.execute_eq]
    using expression_eq decode tx idx paths stream.toArray.toVector item control annex ticks

def verifyWith (evaluate : Decoder → (tx : Host.Tx) → UInt32 → ReleaseHost.Paths tx →
      Bytes → Bytes → Bytes → Option Bytes → UInt32 → Observation)
    (decode : Decoder) (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (paths : ReleaseHost.Paths tx) (ticks : UInt32) : Observation :=
  match witness with
  | [stream,item,control] => evaluate decode tx idx paths stream item control none ticks
  | [stream,item,control,a] => evaluate decode tx idx paths stream item control (some a) ticks
  | _ => CSource.ReleasePublic.zero

def verify := verifyWith spend

/-- The historical scalar verifier had its own codec and grammar.
Here all resident decoders share the public raw-first authentication
contract and the active per-input path service. -/
theorem verify_eq (decode : Decoder) : verify decode = BaseMode.active decode := by
  funext tx idx witness paths ticks
  rcases witness with _|⟨s,_|⟨p,_|⟨c,_|⟨a,_|⟨b,bs⟩⟩⟩⟩⟩
  case cons.cons.cons.nil => exact spend_eq decode tx idx paths s p c none ticks
  case cons.cons.cons.cons.nil => exact spend_eq decode tx idx paths s p c (some a) ticks
  all_goals
    change CSource.ReleasePublic.zero = _
    unfold BaseMode.active BaseMode.activeComparing withInput presentedUsing
    split
    · cases tx.inputs[idx.toNat]? with
      | none => rfl
      | some i =>
        simp only [bind, Option.bind_some, pure]
        cases authenticateUsing Hash.sha256 decode i.spent _ <;> rfl
    · rfl

end RegScript.NanoBase.RawSpend.Active
