import Zstd.Paged.Owners
import Zstd.Paged.AdvanceState
import RegScript.ZstdReplayCopy

/-! At the next output position the owners describe every page that
    has started. The bytes in a slot are precisely the replay of the
    logical prefix, including any unwritten tail of an older page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000


variable {domain : Nat → Prop} {o : Output} {m a bytes initial next : RAM}
  {pos n count dist len : Nat}

def Output.Buffer (o : Output) (m initial bytes : RAM) (pos : Nat) :=
  ∀ i, i < 131072 → m (o.base + i) = Zstd.Physical.replay o.slot initial bytes pos i

structure Output.History (o : Output) (m initial bytes : RAM) (pos : Nat) : Prop where
  stored : o.Stored m
  atPos : o.At m pos
  owners : o.Owners m ((pos+2047)/2048)
  buffer : o.Buffer m initial bytes pos

theorem Output.History.empty (stored : o.Stored m)
    (start : readLE m 4 (o.ptr+8) = 0) (bytes : RAM) :
    o.History m (fun i => m (o.base + i)) bytes 0 := by
  exact ⟨stored,⟨start,by simp,by simp⟩,fun _ bad => by omega,fun _ _ => rfl⟩

theorem Output.History.same (hist : o.History m initial bytes pos)
    (record : ∀ i, o.ptr ≤ i → i < o.ptr+184 → a i = m i)
    (tape : ∀ i, o.start ≤ i → i < o.start+o.tape.size → a i = m i)
    (buffer : ∀ i, o.base ≤ i → i < o.base+131072 → a i = m i) :
    o.History a initial bytes pos := by
  have := o.slot_lt (pos/2048)
  refine ⟨hist.stored.same (fun i l b _ _ => record i l b) tape,⟨?_,?_,?_⟩,
    hist.owners.same (fun i l b => record i (by omega) (by omega)),?_⟩
  · exact (read_same _ _ fun i l b => record i (by omega) (by omega)).trans hist.atPos.position
  · exact fun h => (read_same _ _ fun i l b => record i (by omega) (by omega)).trans
      (hist.atPos.current h)
  · intro h
    refine (read_same _ _ ?_).trans (hist.atPos.owned h)
    unfold owner
    exact fun i l b => record i (by omega) (by omega)
  exact fun i hi => (buffer _ (by omega) (by omega)).trans (hist.buffer i hi)

theorem Output.History.congr (hist : o.History m initial bytes pos)
    (same : ∀ i, i < pos → bytes i = next i) : o.History m initial next pos :=
  ⟨hist.stored,hist.atPos,hist.owners,
    fun i hi => (hist.buffer i hi).trans (Zstd.Physical.replay_congr _ _ same i)⟩

theorem Output.address_eq (o : Output) (pos : Nat) :
    o.address pos = o.base + Zstd.Physical.address o.slot pos := by
  simp only [address,page,Zstd.Physical.address,Nat.add_assoc]

theorem Output.address_bound (o : Output) (pos : Nat) :
    Zstd.Physical.address o.slot pos < 131072 := by
  have := o.slot_lt (pos/2048)
  unfold Zstd.Physical.address
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
