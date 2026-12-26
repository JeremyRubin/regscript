import ExecBankEditFront

/-! The replacement arm forwards deque_store's status unchanged.
  Front insertion increments the count only for a successful copy. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8} {work : Work}

variable {store fwd : Nat} {ok : Bool}

structure EditReturnCode (code : List Insn) (start : Nat) : Prop where
  replace : ∀ op w, runSegment code op 1 (start+67) w = .tail (address (start+72)) w
  front : ∀ op w, runSegment code op 1 (start+394) w =
    if w 10 = 0 then .tail (address (start+72)) w else .tail (address (start+395)) w
  commit : ∀ op w, runSegment code op 5 (start+395) w =
    .read 4 (op.plus (w 9) 12) fun count =>
      let t := put w 10 (op.signed 32 count)
      let t := put t 10 (op.plus (t 10) 1)
      .write 4 (op.plus (w 9) 12) (op.low (t 10))
        (.tail (address (start+72)) (put t 10 (op.plus 0 1)))

theorem EditReturnCode.replaceDone (code : EditReturnCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (call : EditCall text domain s v u pc store (start+67) m pool row fwd ptr len)
    (result : Batch.CallResult text domain back u (start+67) a ok)
    (same : ∀ i, base v+32 ≤ i → i < v 2 → a i = m i) :
    PolicyOp.Answer text domain back v pc a ok := by
  obtain ⟨_, t, held, status, hit⟩ := result
  exact (call.toFrame.keep held same).answer layout image
    (hit.then_tail image (by decide) (code.replace rv t)) status

theorem EditReturnCode.frontFailed (code : EditReturnCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (call : EditCall text domain s v u pc store (start+394) m pool row fwd ptr len)
    (result : Batch.CallResult text domain back u (start+394) a false)
    (same : ∀ i, base v+32 ≤ i → i < v 2 → a i = m i) :
    PolicyOp.Answer text domain back v pc a false := by
  obtain ⟨_, t, held, status, hit⟩ := result
  have step := code.front rv t
  rw [if_pos (show t 10 = 0 from status)] at step
  exact (call.toFrame.keep held same).answer layout image (hit.then_tail image (by decide) step) status

theorem EditReturnCode.frontDone (code : EditReturnCode (loadLinked text 0) start)
    (layout : Layout (loadLinked text 0) start) (image : Link.Image text)
    (call : EditCall text domain s v u pc store (start+394) m pool row fwd ptr len)
    (descriptor : u 9 = row) (result : Batch.CallResult text domain back u (start+394) a true)
    (same : ∀ i, base v+32 ≤ i → i < v 2 → a i = m i)
    (data : SourceOp.Row domain m row arena b first count) (sep : v 2 ≤ row)
    (saved : readLE a 4 (row+12) = count) :
    PolicyOp.Answer text domain back v pc (PushOp.increment a row count) true := by
  obtain ⟨f, t, held, status, hit⟩ := result
  have := data.countBound
  have := data.room
  have step := code.front rv t
  rw [if_neg (show t 10 ≠ 0 by rw [status]; decide)] at step
  have next := hit.then_tail image (by decide) step
  let r := put (put (put t 10 count) 10 (count+1)) 10 1
  have done : Link.AtPC text domain back (f+1+5) (start+72) r (PushOp.increment a row count) := by
    apply next.then_segment image (by decide)
    rw [code.commit, held 9 rfl, descriptor, show rv.plus row 12 = row+12 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) saved ?_
    dsimp only
    rw [show rv.signed 32 count = count from if_pos (by omega),
      show put t 10 count 10 = count from rfl, show rv.plus count 1 = count+1 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.store (show rv.low (count+1) = count+1 from Nat.mod_eq_of_lt (by omega))
      (.tail _ _ _ _)
  have kept : Preserved t r := by
    unfold r
    iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
    exact .put_reg _ _ _ rfl
  exact ((call.toFrame.keep held same).keep kept (a := PushOp.increment a row count)
    (fun i _ hi => store_outside _ _ _ _ _ (by omega))).answer layout image done rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
