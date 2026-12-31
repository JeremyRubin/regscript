import RegScript.BaseMode
import RegScript.Nano.Program.ActiveScan
import RegScript.ReleaseTransport
import RegScript.ReleaseRemaining

namespace RegScript
open CSource Extensions

namespace ReleaseHost

abbrev Paths (tx : Host.Tx) := Fin tx.inputs.length → Option TxGet.AuthenticatedPath

/-- Bind indexed operations to the input that the verifier authenticates.
On a valid witness exactly the fourth item, if present, is the annex.
Neither the path service nor the annex flag can bypass authentication. -/
def withInput (tx : Host.Tx) (idx : UInt32) (witness : List Bytes) (paths : Paths tx)
    (verify : TxGet.Context → PooledEntry.Observation) : PooledEntry.Observation :=
  if h : idx.toNat < tx.inputs.length then
    verify ⟨tx, ⟨idx.toNat,h⟩, witness[3]?.isSome, paths⟩
  else ReleasePublic.zero

end ReleaseHost

namespace BaseMode

/-- The presented host authenticates physical witness bytes before
passing the decoded program to the pooled entry and active interpreter. -/
def activeComparing (decode : ReleaseHost.Decoder) (same : Bytes → Bytes → Bool)
    (reader : ReleaseControl.FrameReader) (sha : Bytes → Bytes) (tx : Host.Tx)
    (idx : UInt32) (witness : List Bytes) (paths : ReleaseHost.Paths tx) (ticks : UInt32) :=
  ReleaseHost.withInput tx idx witness paths fun ctx =>
    ReleaseHost.presentedUsing sha decode
      (fun host items size => ReleasePublic.pooled
        (ReleaseInterpreter.runWithEffects (services ctx) reader)
        host (fun _ _ _ => true) true items size (some ticks)) tx idx witness same

abbrev active (decode : ReleaseHost.Decoder) :=
  activeComparing decode (· == ·) Extensions.reader Hash.sha256

def activeNanoHash (decode : ReleaseHost.Decoder) :=
  activeComparing decode (· == ·) Extensions.reader NanoBase.sha256

def activeNanoFrame (decode : ReleaseHost.Decoder) :=
  activeComparing decode NanoBase.bytesEq NanoBase.ActiveScan.reader NanoBase.sha256

theorem activeNanoHash_eq (decode : ReleaseHost.Decoder) : activeNanoHash decode = active decode := by
  rw [activeNanoHash, NanoBase.sha256_eq]

theorem activeNanoFrame_eq (decode : ReleaseHost.Decoder) : activeNanoFrame decode = active decode := by
  rw [activeNanoFrame, NanoBase.bytesEq_eq, NanoBase.ActiveScan.reader_eq, NanoBase.sha256_eq]

end BaseMode

namespace Headline
open PooledEntry

private def agrees (ticks : UInt32) (actual : Observation)
    (execution : Option ReleaseMachine.State) : Prop :=
  match execution with
  | none => actual = ⟨false, 0, {}⟩
  | some s =>
    actual.ok = true ∧ actual.balance.toNat = s.remaining ∧
    actual.result.remaining.toNat = s.remaining ∧
    actual.result.spent.toNat + s.remaining = ticks.toNat ∧
    actual.result.dispatches.toNat = s.dispatched ∧
    actual.result.hashCalls.toNat = s.hashCalls ∧
    actual.result.hashBlocks.toNat = s.hashBlocks

private theorem success (ctx : TxGet.Context) (host : ReleaseMachine.Host)
    (i : Input) (ticks : UInt32) (valid : i.admissible ticks)
    (entry : Receipt) (paid : atEntry i.decoded.length ticks = some entry)
    (s : ReleaseMachine.State)
    (ran : Extensions.run ctx host i.decoded i.stream entry.remaining.toNat = some s) :
    let r := ReleaseInterpreter.bodyReceipt entry s
    agrees ticks ⟨true, r.remaining, r⟩ (some s) := by
  have fit : ticks.toNat ≤ 16000000 := by
    simp [Input.admissible] at valid
    exact valid.1.2
  obtain ⟨_,_,balance⟩ := entry_arithmetic (ReleasePublic.decoded_bounded valid) paid
  obtain ⟨left,d,c,b⟩ := ReleaseMachine.activeCounters ctx host _ _ _ s ran
  have conv (n : Nat) (h : n ≤ 3 * ticks.toNat) : n.toUInt32.toNat = n :=
    UInt32.toNat_ofNat_of_lt' (by change n < 2^32; omega)
  simp only [agrees, ReleaseInterpreter.bodyReceipt, UInt32.toNat_add,
    conv s.remaining (by omega), conv (entry.remaining.toNat - s.remaining) (by omega),
    conv s.dispatched (by omega), conv s.hashCalls (by omega), conv s.hashBlocks (by omega)]
  simp only [true_and, and_true]
  omega

private theorem pooled (ctx : TxGet.Context) (host : ReleaseMachine.Host)
    (i : Input) (ticks : UInt32) :
    agrees ticks (PooledEntry.pooled i ticks
      (ReleaseInterpreter.bodyServices (Extensions.run ctx) host (fun _ _ _ => true) true))
      (do
        guard (i.admissible ticks)
        guard (Compute.entry i.decoded.length ≤ ticks.toNat)
        Extensions.run ctx host i.decoded i.stream (ticks.toNat - Compute.entry i.decoded.length)) := by
  unfold PooledEntry.pooled verifyInput
  by_cases valid : i.admissible ticks = true
  · simp only [ReleaseInterpreter.bodyServices, valid, guard, ↓reduceIte, bind, pure,
      Option.bind_some]
    cases paid : atEntry i.decoded.length ticks with
    | none =>
      have low : ¬ Compute.entry i.decoded.length ≤ ticks.toNat := by
        rw [atEntry_eq] at paid
        split at paid <;> simp_all
      simp [low, failure, agrees]; rfl
    | some entry =>
      obtain ⟨_,cost,balance⟩ := entry_arithmetic (ReleasePublic.decoded_bounded valid) paid
      have enough : Compute.entry i.decoded.length ≤ ticks.toNat := by omega
      rw [if_pos enough, show ticks.toNat - Compute.entry i.decoded.length = entry.remaining.toNat by omega]
      simp only [Option.bind_some]
      cases ran : Extensions.run ctx host i.decoded i.stream entry.remaining.toNat with
      | none => rfl
      | some s => exact success ctx host i ticks valid entry paid s ran
  · simp [valid, guard, failure, agrees]; rfl


/-- Authentication determines which original spans the pooled entry
must validate, even if decompression changed the program length. -/
private theorem layout {spent : Host.Output} {witness : List Bytes} {e : ReleaseHost.Envelope}
    (auth : ReleaseHost.authenticateWith ZstdHost.decode spent witness = some e) :
    ∃ item control, witness = [e.stream,item,control] ++ e.annex.toList := by
  rw [← ZstdTransport.resident_eq, ← ReleaseTransport.authenticate_resident] at auth
  obtain ⟨input,ok,rest⟩ := Option.bind_eq_some_iff.mp auth
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  obtain ⟨item,path,shape,_⟩ := ReleaseTransport.authenticate_valid ok
  exact ⟨item,_,shape⟩

theorem base_active (tx : Host.Tx) (idx : UInt32) (witness : List Bytes)
    (paths : ReleaseHost.Paths tx) (ticks : UInt32) :
    agrees ticks (BaseMode.active ZstdHost.decode tx idx witness paths ticks) (do
      let input ← tx.inputs[idx.toNat]?
      let e ← ReleaseHost.authenticateWith ZstdHost.decode input.spent witness
      let item ← witness[1]?
      let control ← witness[2]?
      let spans : Input := ⟨e.stream, e.program, item.length, control, e.annex⟩
      guard (spans.admissible ticks)
      ReleaseHost.execute tx idx e paths ticks.toNat) := by
  unfold BaseMode.active BaseMode.activeComparing ReleaseHost.withInput
  by_cases h : idx.toNat < tx.inputs.length
  · rw [dif_pos h]
    simp only [ReleaseHost.presentedUsing, List.getElem?_eq_getElem h, bind, Option.bind_some]
    cases auth : ReleaseHost.authenticateWith ZstdHost.decode tx.inputs[idx.toNat].spent witness with
    | none =>
      unfold ReleaseHost.authenticateWith at auth
      simp only [auth]
      rfl
    | some e =>
      obtain ⟨item,control,shape⟩ := layout auth
      unfold ReleaseHost.authenticateWith at auth
      simp only [auth, Option.bind_some]
      subst witness
      let ctx := ReleaseHost.context tx idx tx.inputs[idx.toNat] e
      let host : ReleaseMachine.Host :=
        {context := ctx, program := e.program, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)}
      have result := pooled ⟨tx,⟨idx.toNat,h⟩,e.annex.isSome,paths⟩ host
        ⟨e.stream,e.program,item.length,control,e.annex⟩ ticks
      unfold ReleaseHost.execute
      rw [dif_pos h]
      cases annex : e.annex <;> rw [annex] at result <;> exact result
  · rw [dif_neg h, List.getElem?_eq_none (by omega)]
    rfl

end Headline
end RegScript
