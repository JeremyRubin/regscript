import PushCommit

/-! Nonempty payloads pass through the linked memmove boundary.
  For an empty payload the same descriptor update runs immediately. -/
namespace RegScript.RV64.SailProof.PushOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {v w t : Registers} {push fuel pc pool count first arena target p : Nat} {b : ReleaseDirectory.Bank} {xs : List UInt8}

structure CopyCode (code : List Insn) (push : Nat) : Prop where
  empty : ∀ op w, runSegment code op 1 (push+60) w =
    if w 13 = 0 then .tail (address (push+65)) w else .tail (address (push+61)) w
  setup : ∀ op w, runSegment code op 2 (push+61) w =
    .tail (address (push+63)) (put (put w 11 (op.plus (w 12) 0)) 12 (op.plus (w 13) 0))
  call : Replay.callTarget code (push+63) = some (address 49154)

theorem Frame.restored (frame : Frame domain v w pc m) (same : Restores w t)
    (keep : ∀ k, base v ≤ k → k < v 2 → a k = m k) : Frame domain v t pc a := by
  have := frame.stack.top
  exact ⟨frame.stack, (same 2 (by decide) rfl).trans frame.sp,
    fun i quiet ra sp old => (same i ra quiet).trans (frame.fixed i quiet ra sp old),
    (read_same _ _ (fun k lo hi => keep k (by omega) (by omega))).trans frame.ra,
    (read_same _ _ (fun k lo hi => keep k (by omega) (by omega))).trans frame.bank⟩

theorem CopyCode.run (code : CopyCode (loadLinked text 0) push)
    (commit : CommitCode (loadLinked text 0) push) (layout : Layout (loadLinked text 0) push)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (push+60) w m)
    (payload : Payload domain v w pc m pool p xs.length target)
    (value : SourceOp.Borrow domain m p xs)
    (room : target + xs.length ≤ 2^64) (mapped : Mapped domain xs.length target)
    (apart : ∀ i, base v ≤ i → i < v 2 → i < target ∨ target+xs.length ≤ i)
    (away : v 2 ≤ pool)
    (data : SourceOp.Row domain (Link.moveBytes m target p xs.length) pool arena b first count) :
    Link.ThroughMoves text domain (fun back =>
      Batch.CallResult text domain back v pc
        (commitRow (Link.moveBytes m target p xs.length) pool first count b.capacity) true) s := by
  have branch := code.empty rv w
  rw [payload.size] at branch
  by_cases empty : xs.length = 0
  · rw [if_pos empty] at branch
    have noWrite : Link.moveBytes m target p xs.length = m :=
      funext fun k => if_neg (by omega)
    rw [noWrite] at data ⊢
    obtain ⟨_, steps, ready, mem⟩ := hit.then_tail image (by decide) branch
    obtain ⟨_, _, kept, ok, _, last, result⟩ := commit.run layout image ready mem
      payload.toFrame payload.bankPtr away data
    exact .done ⟨_, _, kept, ok, _, steps.append last, result⟩
  rw [if_neg empty] at branch
  have start := hit.then_tail image (by decide) branch
  let r := put (put (put w 11 p) 12 xs.length) 1 (address (push+65))
  have := value.room
  have invoke : Link.AtPC text domain s (fuel+5) 49154 r m := by
    have args := start.then_tail image (by decide) (code.setup rv w)
    apply args.then_tail image (k := 2) (by decide)
    rw [Replay.direct_call code.call, payload.data, payload.size,
      show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega),
      show rv.plus xs.length 0 = xs.length from Nat.mod_eq_of_lt (by omega)]
  have slot : r 10 = target := payload.slot
  have abi : Link.MoveCall domain r (push+65) := by
    refine ⟨rfl, ?_, ?_, Nat.le_of_lt value.room, value.mapped⟩
    · rw [slot]; exact room
    rw [slot]; exact mapped
  refine .call invoke abi ?_
  intro back u ready mem same
  rw [slot] at mem
  have restore : Restores w u := by
    intro i ra q
    rw [same i ra q]
    have ne : i ≠ 11 ∧ i ≠ 12 := by simp [volatile] at q; omega
    simp only [r, put, ne, ra, ↓reduceIte]
  have frame : Frame domain v u pc (Link.moveBytes m target p xs.length) :=
    payload.restored restore fun k lo hi => if_neg (by have := apart k lo hi; omega)
  exact .done (commit.run layout image ready mem frame
    ((restore 8 (by decide) rfl).trans payload.bankPtr) away data)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PushOp
