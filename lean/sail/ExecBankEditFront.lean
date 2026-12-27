import ExecBankEditCall

/-! Front insertion wraps the descriptor's first index before the
  copy. Only the success path will publish a larger count. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {s back : Cpu} {m a z : RAM} {v w t u : Registers}
  {start fuel pc pool row ptr len n first count arena lengths workspace width reg id age : Nat}
  {b : ReleaseDirectory.Bank} {xs : List UInt8} {work : Work}

variable {store cap : Nat}

def previous (first cap : Nat) := if first = 0 then cap-1 else first-1

def retreat (m : RAM) (row first cap : Nat) :=
  storeLE m 4 (row+8) (previous first cap)

def frontArgs (op : Alu) (w : Registers) (ptr len : Nat) :=
  let t := put (put w 13 ptr) 14 len
  put (put (put t 10 (op.plus (w 8) 0)) 11 (op.plus (w 9) 0)) 12 (op.plus 0 0)

structure FrontCode (code : List Insn) (start store : Nat) : Prop where
  head : ∀ op w, runSegment code op 2 (start+382) w =
    .read 4 (op.plus (w 9) 8) fun first =>
      let t := put w 10 (op.signed 32 first)
      if t 10 ≠ 0 then .tail (address (start+385)) t else .tail (address (start+384)) t
  wrap : ∀ op w, runSegment code op 1 (start+384) w =
    .read 4 (op.plus (w 9) 4) fun cap =>
      .tail (address (start+385)) (put w 10 (op.signed 32 cap))
  shift : ∀ op w, runSegment code op 2 (start+385) w =
    let t := put w 10 (op.plus (w 10) (2^64-1))
    .write 4 (op.plus (w 9) 8) (op.low (t 10)) (.tail (address (start+387)) t)
  args : ∀ op w, runSegment code op 5 (start+387) w =
    .read 8 (op.plus (w 2) 8) fun ptr =>
    .read 8 (op.plus (w 2) 16) fun len =>
      .tail (address (start+392)) (frontArgs op w ptr len)
  call : Replay.callTarget code (start+392) = some (address store)

private theorem FrontCode.headIndex (code : FrontCode (loadLinked text 0) start store)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+382) w m)
    (descriptor : w 9 = row) (data : SourceOp.Row domain m row arena b first count) :
    ∃ f t, Preserved w t ∧ t 10 = previous first b.capacity+1 ∧
      Link.AtPC text domain s f (start+385) t m := by
  have := data.room
  have := data.small
  have := data.cursor
  let t := put w 10 first
  have step : Link.AtPC text domain s (fuel+2) (if first ≠ 0 then start+385 else start+384) t m := by
    apply hit.then_segment image (by decide)
    rw [code.head, descriptor, show rv.plus row 8 = row+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.start ?_
    dsimp only
    rw [show rv.signed 32 first = first from if_pos (by omega)]
    change Link.Reaches _ (if first ≠ 0 then _ else _) _ _
    split <;> exact Link.Reaches.tail _ _ _ _
  have kept : Preserved w t := .put_reg _ _ _ rfl
  split at step
  · rename_i nz
    exact ⟨_,t,kept, show first = _ by rw [previous, if_neg nz]; omega,step⟩
  rename_i zero
  refine ⟨fuel+2+1, put t 10 b.capacity, kept.trans (.put_reg _ _ _ rfl),
    show b.capacity = _ by rw [previous, if_pos (by omega)]; omega, ?_⟩
  apply step.then_segment image (by decide)
  rw [code.wrap, show t 9 = row from descriptor,
    show rv.plus row 4 = row+4 from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega)) data.capacity ?_
  rw [show rv.signed 32 b.capacity = b.capacity from if_pos (by omega)]
  exact Link.Reaches.tail _ _ _ _

private theorem FrontCode.moveHead (code : FrontCode (loadLinked text 0) start store)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+382) w m)
    (frame : Frame domain v w pc m) (descriptor : w 9 = row)
    (separate : v 2 ≤ row) (data : SourceOp.Row domain m row arena b first count) :
    let a := retreat m row first b.capacity
    ∃ f t, Frame domain v t pc a ∧ Preserved w t ∧ Link.AtPC text domain s f (start+387) t a := by
  intro a
  obtain ⟨f, r, held, arg, step⟩ := code.headIndex image hit descriptor data
  have := data.room
  have := data.small
  have := data.cursor
  have bound : previous first b.capacity < b.capacity := by unfold previous; split <;> omega
  let t := put r 10 (previous first b.capacity)
  have same : Preserved w t := held.trans (.put_reg _ _ _ rfl)
  refine ⟨f+2,t,frame.keep same (fun i _ hi => store_outside _ _ _ _ _ (by omega)), same, ?_⟩
  apply step.then_segment image (by decide)
  rw [code.shift, arg, held 9 rfl, descriptor,
    show rv.plus row 8 = row+8 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (previous first b.capacity+1) (2^64-1) = previous first b.capacity by
      simp only [rv, add]; omega]
  exact Link.Reaches.store
    (show rv.low (previous first b.capacity) = previous first b.capacity from Nat.mod_eq_of_lt (by omega))
    (.tail _ _ _ _)

theorem FrontCode.callStore (code : FrontCode (loadLinked text 0) start store)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+382) w m)
    (frame : Frame domain v w pc m) (deques : w 8 = pool) (room : pool < 2^64)
    (descriptor : w 9 = row) (separate : v 2 ≤ row)
    (data : SourceOp.Row domain m row arena b first count)
    (source : readLE m 8 (base v+8) = ptr) (size : readLE m 8 (base v+16) = len) :
    ∃ u, EditCall text domain s v u pc store (start+394) (retreat m row first b.capacity)
      pool row 0 ptr len ∧ u 9 = row := by
  obtain ⟨f,r,active,held,step⟩ := code.moveHead image hit frame descriptor separate data
  have := data.room
  have := frame.stack.top
  have := frame.stack.fits 2
  let t := frontArgs rv r ptr len
  let a := retreat m row first b.capacity
  have next : Link.AtPC text domain s (f+5) (start+392) t a := by
    apply step.then_segment image (by decide)
    rw [code.args, active.sp,
      show rv.plus (base v) 8 = base v+8 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (base v) 16 = base v+16 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
      ((read_same _ _ (fun i lo hi => store_outside _ _ _ _ i (by omega))).trans source) ?_
    exact Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
      ((read_same _ _ (fun i lo hi => store_outside _ _ _ _ i (by omega))).trans size) (.tail _ _ _ _)
  have entry := next.then_tail image (by decide) (Replay.direct_call code.call _)
  have kept : Frame domain v t pc a := by
    unfold t frontArgs
    iterate 5 apply Frame.put _ _ _ (by decide)
    exact active
  refine ⟨_, ⟨kept.put 1 (address (start+394)) (by decide), rfl,
    ⟨?_, ?_, rfl, rfl, rfl⟩, _, entry⟩, (held 9 rfl).trans descriptor⟩
  · change rv.plus (r 8) 0 = pool
    rw [held 8 rfl,deques]; exact Nat.mod_eq_of_lt room
  change rv.plus (r 9) 0 = row
  rw [held 9 rfl,descriptor]; exact Nat.mod_eq_of_lt (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
