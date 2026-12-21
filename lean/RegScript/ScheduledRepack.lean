import RegScript.Scheduled
import RegScript.ExecutionSchedule
import RegScript.ZstdOriginal
import RegScript.ReleaseRepack

/-! Repack an accepted P2 spend, keeping the same block bytes and
transaction. This is a property of the encoding, not a consensus
requirement to use the greedy schedule. -/
namespace RegScript.Scheduled

open CSource PooledEntry ReleaseRepack

private def request (e : ReleaseHost.Envelope) (path : Bytes) (length : Nat) : PooledEntry.Input :=
  ⟨e.stream,e.program,length,0xdb :: path,e.annex⟩

def service (tx : Host.Tx) (idx : UInt32) (prev : Host.Input)
    (e : ReleaseHost.Envelope) : ReleaseMachine.Host :=
  let ctx := ReleaseHost.context tx idx prev e
  { context := ctx, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg)
    mainSize := 0, siteAt := fun _ _ => none }

private theorem entry {tx : Host.Tx} {idx : UInt32} {prev witness input item path}
    (spent : tx.inputs[idx.toNat]? = some prev)
    (auth : ReleaseTransport.authenticate ZstdTransport.spec prev.spent witness = some input)
    (shape : witness = [input.envelope.stream, item, 0xdb :: path] ++ input.envelope.annex.toList)
    (ticks : UInt32) :
    verify tx idx witness ticks =
      PooledEntry.pooled (request input.envelope path item.length) ticks
        (ReleaseInterpreter.bodyServices (ExecutionReads.run input.schedule)
          (service tx idx prev input.envelope) (fun _ _ _ => true) true) := by
  unfold verify present
  rw [ZstdTransport.decode_eq, spent]
  simp only [bind, Option.bind_some, auth]
  rw [shape]
  obtain ⟨⟨program, stream, leaf, annex, physical, declared⟩, schedule⟩ := input
  cases annex <;> rfl

/-- The greedy assignment depends on the matches of these blocks
and the field reads of this execution. -/
def Greedy (host : ReleaseMachine.Host) (args : Bytes) (remaining physical : Nat)
    (old new : Bytes) (tape : ByteArray) : Prop :=
  ∃ body result xs choices,
    Zstd.taggedItem body = (⟨old.toArray⟩ : ByteArray) ∧
    Zstd.decodeWith Zstd.wire (Zstd.taggedItem body) physical = some result ∧
    ExecutionReads.Trace host result.output.toList args remaining xs ∧
    PageSchedule.greedy 64 (ExecutionReads.lastUse result xs) ((result.output.size+2047)/2048) =
      some choices ∧
    tape = Zstd.packChoices choices ∧
    Zstd.taggedItem (Zstd.retape body tape) = (⟨new.toArray⟩ : ByteArray)

private theorem replay {host : ReleaseMachine.Host} {args program : Bytes} {remaining physical : Nat}
    {old : Bytes} {tape : ByteArray} {state}
    (decoded : ZstdTransport.spec ⟨old.toArray⟩ physical = some ⟨program, some tape⟩)
    (ran : ExecutionReads.run (some tape) host program args remaining = some state) :
    ∃ item newTape, item.length = old.length ∧ Greedy host args remaining physical old item newTape ∧
      ZstdTransport.spec ⟨item.toArray⟩ physical = some ⟨program, some newTape⟩ ∧
      ExecutionReads.run (some newTape) host program args remaining = some state := by
  obtain ⟨body, result, oldEq, wire, rfl, large, matchesOk⟩ := Zstd.original decoded
  rw [← oldEq] at wire
  obtain ⟨xs, trace⟩ := ExecutionReads.trace_exists host result.output.toList args remaining
  obtain ⟨exec, stop, reads⟩ := (trace.accepted tape state).mp ran
  rw [Array.length_toList] at reads
  have bounds := Zstd.PageRead.check_bounds reads
  have valid := (Zstd.PageRead.combined_iff tape xs bounds (Zstd.Native.lastUse result.trace)).mpr
    ⟨matchesOk, stop, reads⟩
  obtain ⟨choices, greedy, _, placement, len, pad⟩ := Zstd.packed_six_bit_tape valid.fits
  let next := Zstd.packChoices choices
  have format : Zstd.TapeFits result.output.size next := ⟨len,pad⟩
  obtain ⟨same, _, transport⟩ := Zstd.decode_retape wire large format
  obtain ⟨decoded', ran'⟩ :=
    (trace.replacement_iff wire large format state).mpr ⟨exec,bounds,placement⟩
  rw [decoded'] at transport
  let candidate := Zstd.taggedItem (Zstd.retape body next)
  have packed : (⟨candidate.data.toList.toArray⟩ : ByteArray) = candidate := by simp
  refine ⟨candidate.data.toList, next, ?_, ⟨body,result,xs,choices,oldEq,wire,trace,greedy,rfl,
    packed.symm⟩, ?_, ran'⟩
  · rw [oldEq] at same
    rw [Array.length_toList]
    change candidate.data.size = old.toArray.size at same
    exact same.trans (List.size_toArray)
  · rw [packed]
    exact transport

/-- Any successful scheduled spend admits a greedy presentation
of the same physical size. If the replacement misses the raw
commitment, the verifier authenticates the original leaf and
reports exactly the same counters and balance. -/
theorem repack {tx : Host.Tx} {idx : UInt32} {prev witness input tape ticks} {r : Receipt}
    (spent : tx.inputs[idx.toNat]? = some prev)
    (auth : ReleaseTransport.authenticate ZstdTransport.spec prev.spent witness = some input)
    (scheduled : input.schedule = some tape)
    (ok : verify tx idx witness ticks = ⟨true,r.remaining,r⟩) :
    ∃ old path initial item newTape,
      witness = [input.envelope.stream, old, 0xdb :: path] ++ input.envelope.annex.toList ∧
      atEntry input.envelope.program.length ticks = some initial ∧
      Greedy (service tx idx prev input.envelope) input.envelope.stream initial.remaining.toNat
        (Host.witnessSize witness) old item newTape ∧
      item.length = old.length ∧
      Host.witnessSize (replaceItem witness item) = Host.witnessSize witness ∧
      (ReleaseTransport.committed prev.spent 0xda path item = false →
        ReleaseTransport.authenticate ZstdTransport.spec prev.spent (replaceItem witness item) =
          some ⟨input.envelope, some newTape⟩ ∧
        verify tx idx (replaceItem witness item) ticks = ⟨true,r.remaining,r⟩) := by
  obtain ⟨old,path,shape,_,_,decoded⟩ := ReleaseTransport.authenticate_scheduled auth scheduled
  rw [entry spent auth shape, scheduled] at ok
  obtain ⟨adm,_,initial,paid,ran,_⟩ := (success_iff ..).mp ok
  simp only [ReleaseInterpreter.bodyServices, request] at ran
  obtain ⟨state, success, counts⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨item, newTape, length, greedy, fresh, execution⟩ := replay decoded success
  refine ⟨old,path,initial,item,newTape,shape,paid,greedy,length,replaceItem_size shape length,?_⟩
  intro miss
  have changed := (ReleaseRepack.authenticate auth shape length miss fresh).2
  refine ⟨changed, ?_⟩
  have newShape : replaceItem witness item =
      [input.envelope.stream, item, 0xdb :: path] ++ input.envelope.annex.toList := by
    simp [replaceItem, shape]
  rw [entry spent changed newShape, length]
  exact (success_iff ..).mpr ⟨adm,rfl,initial,paid,
    Option.map_eq_some_iff.mpr ⟨state,execution,counts⟩,rfl⟩

end RegScript.Scheduled
