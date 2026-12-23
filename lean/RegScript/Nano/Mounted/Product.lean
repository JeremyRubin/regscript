import RegScript.Nano.Walk.Product
import RegScript.Nano.Values.FieldWorkspace

set_option maxRecDepth 8192
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch ReleaseMachine ProductALU

private theorem finishWrite (st : ReleaseMachine.State) (empty : st.code=[]) (dst : Nat) (v : Bytes) :
    FramedPolicy.finish (ReleaseMachine.write dst v st) =
      (ReleaseMachine.write dst v st).map Prod.snd := by
  cases hit : ReleaseMachine.write dst v st with
  | none => rfl
  | some p =>
    obtain ⟨⟨⟩,t⟩ := p
    have done_ : t.code=[] := (congrArg ReleaseMachine.State.code (writeFields dst v st t hit)).trans empty
    simp [FramedPolicy.finish,done_,guard]

theorem productWrites (i : Input s extra) (regions : BorrowedRegions i) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st) (empty : st.code=[])
    (a b : Layout Width (M s extra)) (ta : Temporary s extra a) (tb : Temporary s extra b)
    (lo hi : Nat) (x y : Bytes) (left : valueOf a f=x) (right : valueOf b f=y)
    (small : x.length≤520) (large : y.length≤520) :
    Option.Rel (holds i refs os)
      (eval (.seq (WalkValue.write (MountedSeed.store s extra) b (by decide) hi)
        (WalkValue.write (MountedSeed.store s extra) a (by decide) lo)) f)
      (publish lo hi st (x,some y)) := by
  have first := writeRow i refs os f st b (before_symm _ _ tb.store) old hi y right large regions.store
  have kept := WalkValue.write_source (MountedSeed.store s extra) b (by decide) hi f st
    old.1.values (before_symm _ _ tb.store) (right ▸ large)
  rw [right] at kept
  rw [eval]
  change Option.Rel _ _ (FramedPolicy.finish ((ReleaseMachine.write hi y st).bind
    fun r => ReleaseMachine.write lo x r.2))
  cases saved : ReleaseMachine.write hi y st with
  | none =>
    rw [saved] at kept
    rw [kept]
    exact .none
  | some p =>
    obtain ⟨⟨⟩,t⟩ := p
    rw [saved] at kept
    obtain ⟨g,ran,_,same⟩ := kept
    rw [saved,ran] at first
    have held : holds i refs os g t := by cases first with | some h => exact h
    have still : a.get g=a.get f := funext fun j =>
      same _ (WalkValue.outside_writer _ _ _ (before_symm _ _ ta.store j))
    have done_ : t.code=[] := (congrArg ReleaseMachine.State.code (writeFields hi y st t saved)).trans empty
    rw [ran,Option.bind_some,Option.bind_some,finishWrite t done_]
    exact writeRow i refs os g t a (before_symm _ _ ta.store) held lo x
      (by rw [←left,valueOf,valueOf,still]) small regions.store


theorem productEmit (i : Input s extra) (regions : BorrowedRegions i) (refs os)
    (f : Frame (M s extra)) (st : ReleaseMachine.State) (old : holds i refs os f st)
    (empty : st.code=[]) (out : Layout PacketWidth (M s extra)) (tmp : Temporary s extra out)
    (lo hi : Nat) (acc : Bool) (read : Fin 4 → Option UInt64)
    (hit : ValueALU.packet (bits (out.get f)) = result acc read) :
    Option.Rel (holds i refs os)
      (eval (emit (MountedSeed.store s extra) out (by decide) lo hi) f)
      ((result acc read).bind (publish lo hi st)) := by
  rw [fields] at hit
  rw [emit,eval]
  cases value : result acc read with
  | none =>
    rw [value] at hit
    split at hit
    · contradiction
    · rename_i invalid
      rw [if_neg invalid]
      exact .none
  | some p =>
    rw [value] at hit
    have shape : ∃ n, p=(ReleaseWords.word n,some (ReleaseWords.word (n/2^64))) := by
      cases acc <;> simp [ProductALU.result,bind,Option.bind_eq_some_iff] at value
      · obtain ⟨a,_,b,_,rfl⟩ := value
        exact ⟨_,rfl⟩
      · obtain ⟨a,_,b,_,c,_,d,_,rfl⟩ := value
        exact ⟨_,rfl⟩
    obtain ⟨n,rfl⟩ := shape
    split at hit
    · rename_i ok
      rw [if_pos ok,eval]
      split at hit
      · rename_i wide_
        rw [if_pos wide_,Option.bind_some]
        simp only [Option.some.injEq,Prod.mk.injEq] at hit
        exact productWrites i regions refs os f st old empty _ _ (tmp.inside low) (tmp.inside high)
          lo hi _ _ hit.1 hit.2 (by simp [ReleaseWords.word,VM.bigEndian])
          (by simp [ReleaseWords.word,VM.bigEndian])
      · simp at hit
    · contradiction

end RegScript.NanoBase.MountedTrace
