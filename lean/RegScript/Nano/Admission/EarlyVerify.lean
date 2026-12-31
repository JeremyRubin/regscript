import RegScript.Nano.Admission.EarlyReceipt
import RegScript.Nano.Admission.EntryReceipt
import RegScript.BaseMode

namespace RegScript.NanoBase.EarlyVerify
open CompiledEnvelope

def publish (word : BitVec 65) : PooledEntry.Observation :=
  match EntryProgram.unpack word with
  | none => CSource.ReleasePublic.zero
  | some r => ⟨true,r.remaining,r⟩

private theorem markerReceipt (input : PooledEntry.Input) (t : UInt32) (host : ReleaseMachine.Host)
    (header : Compute.readHeader (input.decoded.map UInt8.toFin) = some (hdr,tail))
    (fast : FlatMarker.accepts input.decoded) :
    let s := EntryProgram.Shape.ofInput input
    let heads := EntryProgram.heads input
    PooledEntry.pooled input t (ReleaseInterpreter.bodyServices ReleaseInterpreter.run host (fun _ _ _ => true) true) =
      publish (EntryProgram.expected s heads.1 heads.2 input.decoded.length t.toNat 0) := by
  obtain ⟨main,dir,scanned,_⟩ := FlatMarker.sound input.decoded hdr tail header fast
  have body (balance : Nat) : ReleaseInterpreter.run host input.decoded input.stream balance =
      some ({banks := ReleaseInterpreter.initialBanks [], stream := input.stream, remaining := balance} : ReleaseMachine.State) := by
    simp [ReleaseInterpreter.run,ReleaseInterpreter.runUsing,ReleaseInterpreter.runWithEffects,dir,
      scanned,guard,ReleaseControl.definitionsUsing,ReleaseControl.scanDefinitions,
      ReleaseDirectory.Directory.cursorBanks]
  dsimp only
  rw [publish, EntryProgram.expected_entry]
  unfold PooledEntry.pooled PooledEntry.verifyInput
  cases allowed : input.admissible t <;> simp only [guard,if_true,Bool.false_eq_true,if_false,
    bind,pure,failure,Option.bind_none,Option.bind_some,ReleaseInterpreter.bodyServices]
  · rfl
  · rw [PooledEntry.atEntry_eq]
    by_cases funded : Compute.entry input.decoded.length ≤ t.toNat
    · simp only [funded,if_true,Option.bind_some,body,Option.map_some,ReleaseInterpreter.bodyReceipt]
      simp
    · simp [funded,CSource.ReleasePublic.zero]; rfl

private def presentedFields (dec : ReleaseHost.Decoder) (spent : Host.Output) (s p c : Bytes) (annex : Option Bytes) :=
  let n := Host.witnessSize ([s,p,c]++annex.toList)
  fields s p c annex spent.script (dec ⟨p.toArray⟩ n)

private def frame (dec : ReleaseHost.Decoder) (spent : Host.Output) (s p c : Bytes) (annex : Option Bytes)
    (ticks : UInt32) := (EarlyReceipt.evaluate annex.isSome (presentedFields dec spent s p c annex) ticks).map publish

private theorem presented_eq (dec : ReleaseHost.Decoder) (spent : Host.Output) (s p c : Bytes) (annex : Option Bytes) :
    let vs := presentedFields dec spent s p c annex
    ReleaseHost.authenticateUsing Hash.sha256 dec spent ([s,p,c]++annex.toList) =
      spec annex.isSome (fun i => (vs i).length) vs := by
  rw [← CompiledEnvelope.authenticate_eq]
  cases annex with
  | none => exact CompiledEnvelope.evaluate_eq false _
  | some a => exact CompiledEnvelope.evaluate_eq true _

private theorem spec_header (annex : Bool) (w : Sizes) (vs : Fields UInt8) (e : ReleaseHost.Envelope)
    (he : spec annex w vs = some e) :
    ∃ hdr tail, Compute.readHeader (e.program.map UInt8.toFin) = some (hdr,tail) := by
  unfold spec at he
  cases fr : framing annex w (vs 2) (vs 3) <;> simp only [fr,guard,if_false,if_true,Bool.false_eq_true,bind,
    failure,Option.bind_none] at he
  · contradiction
  cases chosen : Candidate.spec (vs 1) ((vs 2).drop 1) (vs 4) (if (vs 6).headD 0=1 then some (vs 5) else none) with
  | none => rw [chosen] at he; contradiction
  | some sel =>
    simp only [chosen,Option.bind_some] at he
    cases h : Compute.readHeader (sel.program.map UInt8.toFin) with
    | none => simp [h] at he
    | some pair => cases he' : pair; simp only [h,he',Option.bind_some] at he; cases he; exact ⟨_,_,he' ▸ h⟩

private theorem frame_sound (dec : ReleaseHost.Decoder) (spent : Host.Output) (s p c : Bytes) (annex : Option Bytes)
    (ticks : UInt32) (obs : PooledEntry.Observation) (ok : frame dec spent s p c annex ticks = some obs) :
    ∃ e, ReleaseHost.authenticateUsing Hash.sha256 dec spent ([s,p,c]++annex.toList) = some e ∧
      ∀ host, CSource.ReleasePublic.pooled ReleaseInterpreter.run host (fun _ _ _ => true) true
        ([s,e.program,c]++annex.toList) p.length (some ticks) = obs := by
  let vs := presentedFields dec spent s p c annex
  let w := fun i => (vs i).length
  rw [frame,EarlyReceipt.evaluate_eq] at ok
  cases select : spec annex.isSome w vs with
  | none =>
    change (Option.map publish ((spec annex.isSome w vs).bind _)) = some obs at ok
    simp [select] at ok
  | some e =>
    change (Option.map publish ((spec annex.isSome w vs).bind _)) = some obs at ok
    rw [select,Option.bind_some] at ok
    by_cases yes : FlatMarker.accepts e.program = true
    · simp only [EarlyReceipt.response,yes,if_true,Option.map_some,Option.some.injEq] at ok
      subst obs
      obtain ⟨hdr,tail,header⟩ := spec_header _ _ _ _ select
      refine ⟨e, (presented_eq dec spent s p c annex).trans select, ?_⟩
      intro host
      let entry : PooledEntry.Input := ⟨s,e.program,p.length,c,annex⟩
      have h := markerReceipt entry ticks host header yes
      cases annex <;> exact h
    · simp [EarlyReceipt.response,yes] at ok

def verifyWith (dec : ReleaseHost.Decoder) (tx : Host.Tx) (idx : UInt32) (w : List Bytes) (ticks : UInt32) := do
  let i ← tx.inputs[idx.toNat]?
  match w with
  | [s,p,c] => frame dec i.spent s p c none ticks
  | [s,p,c,last] => frame dec i.spent s p c (some last) ticks
  | _ => none

theorem verifyWith_sound (dec : ReleaseHost.Decoder) (tx : Host.Tx) (idx : UInt32) (w : List Bytes)
    (ticks : UInt32) (obs : PooledEntry.Observation) (out : verifyWith dec tx idx w ticks = some obs) :
    ReleaseHost.presentedUsing Hash.sha256 dec (fun h wi n => CSource.ReleasePublic.pooled
      ReleaseInterpreter.run h (fun _ _ _ => true) true wi n (some ticks)) tx idx w = obs := by
  unfold verifyWith at out
  unfold ReleaseHost.presentedUsing
  cases current : tx.inputs[idx.toNat]? with
  | none => simp [current] at out
  | some i =>
    simp only [current,bind,Option.bind_some] at out ⊢
    rcases w with _|⟨s,_|⟨p,_|⟨c,_|⟨a,_|⟨_,_⟩⟩⟩⟩⟩
    all_goals try contradiction
    · obtain ⟨e,auth,paid⟩ := frame_sound dec i.spent s p c none ticks obs out
      change ReleaseHost.authenticateUsing Hash.sha256 dec i.spent [s,p,c] = some e at auth
      rw [auth]; exact paid _
    · obtain ⟨e,auth,paid⟩ := frame_sound dec i.spent s p c (some a) ticks obs out
      change ReleaseHost.authenticateUsing Hash.sha256 dec i.spent [s,p,c,a] = some e at auth
      rw [auth]; exact paid _

def verify := verifyWith FourHWire.decode

theorem verify_sound (tx : Host.Tx) (idx : UInt32) (w : List Bytes) (ticks : UInt32)
    (obs : PooledEntry.Observation) (ok : verify tx idx w ticks = some obs) :
    BaseMode.verify tx idx w ticks = obs := verifyWith_sound FourHWire.decode tx idx w ticks obs ok

end RegScript.NanoBase.EarlyVerify
