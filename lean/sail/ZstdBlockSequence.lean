import ZstdBlockPayload

/-! The first sequence-count byte is read immediately after the raw or
  RLE data. A zero byte selects the literal-only path, which forbids
  trailing input and requires a positive output count. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def sequenceByte (w : Registers) (m : RAM) := readLE m 1 (w 11+used w m)

structure HeadRegs (w : Registers) (m : RAM) (t : Registers) : Prop extends Fixed w t where
  state : t 10 = w 10
  out : t 13 = w 13
  limit : t 14 = w 14
  count : t 15 = literalCount w m
  next : t 9 = w 11+used w m
  left : t 18 = w 12-used w m-1
  first : t 26 = sequenceByte w m

structure EmitCall (w : Registers) (m : RAM) (t : Registers) (start : Nat) : Prop extends Fixed w t where
  link : t 1 = address (start+250)
  state : t 10 = w 10
  output : t 11 = w 13
  literals : t 12 = sp w+96
  count : t 13 = literalCount w m

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start emit fuel : Nat}

private theorem values (op : Alu) (t : Registers) (x : Nat) :
    count op t x 15 = op.addWord (t 8) 0 ∧ count op t x 18 = op.plus (t 18) (2^64-1) :=
  ⟨rfl, rfl⟩

private theorem headRegs (h : Input domain w) (room : used w m < w 12)
    (regs : PayloadRegs w m t) : HeadRegs w m (count rv t (sequenceByte w m)) := by
  have := literalCount.fits w m
  have := h.fits 12
  let x := sequenceByte w m
  have saved := ((regs.toFixed.put (i := 26) (by decide) (by decide) x).put
    (i := 15) (by decide) (by decide) (rv.addWord (t 8) 0)).put (i := 18)
    (by decide) (by decide) (rv.plus (t 18) (2^64-1))
  refine ⟨saved, regs.state, regs.out, regs.limit, (values rv t x).1.trans ?_, regs.next,
    (values rv t x).2.trans ?_, rfl⟩
  · rw [regs.count]
    change addw (literalCount w m) 0 = _
    rw [addw, Nat.mod_eq_of_lt (by omega), sx, if_pos (by omega)]
    rfl
  rw [regs.left]
  change (w 12-used w m+(2^64-1)) % 2^64 = _
  omega

theorem SequenceCode.readCount (code : SequenceCode (loadLinked text 0) start emit)
    (entry : EntryCode (loadLinked text 0) start) (plain : PlainCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m) (h : Input domain w)
    (raw : kind (byte w m) ≤ 1) (limit : literalCount w m ≤ w 14) (room : used w m < w 12) :
    ∃ u, HeadRegs w m u ∧ Link.AtPC text domain s (fuel+57)
      (if sequenceByte w m = 0 then start+242 else start+135) u (prepared w m) := by
  have := h.range
  obtain ⟨r, regs, paid⟩ := code.payload entry plain image hit h raw limit room
  obtain ⟨covered, val⟩ := h.load (prepared.scratch w m) _ room
  refine ⟨_, headRegs h room regs, ?_⟩
  apply paid.then_segment image (k := 4) (by decide)
  rw [code.head, regs.next,
    show rv.plus (w 11+used w m) 0 = w 11+used w m from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load covered (show readLE _ _ _ = sequenceByte w m from val) ?_
  dsimp only
  split <;> exact Link.Reaches.tail _ _ _ _

theorem SequenceCode.noSequences (code : SequenceCode (loadLinked text 0) start emit)
    (image : Link.Image text) (regs : HeadRegs w m t)
    (hit : Link.AtPC text domain s fuel (start+242) t (prepared w m)) :
    let r := put t 11 0
    HeadRegs w m r ∧ Link.AtPC text domain s (fuel+3)
      (if w 12-used w m-1 ≠ 0 ∨ literalCount w m = 0 then start+503 else start+245)
      r (prepared w m) := by
  refine ⟨⟨regs.toFixed.keep (Preserved.put_reg _ 11 _ rfl), regs.state, regs.out, regs.limit,
    regs.count, regs.next, regs.left, regs.first⟩, ?_⟩
  have step := code.trailing rv t
  dsimp only at step
  rw [regs.left, show rv.plus 0 0 = 0 from rfl] at step
  split at step
  · rename_i tail
    rw [if_pos (.inl tail)]
    have back := (hit.then_tail image (by decide) step).weaken 1
    rw [show 1+(fuel+2) = fuel+3 by omega] at back
    exact back
  rename_i last
  have more := hit.then_tail image (by decide) step
  apply more.then_segment image (k := 1) (by decide)
  rw [code.zero, show put t 11 0 15 = literalCount w m from regs.count]
  simp only [last, false_or]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem SequenceCode.emitCall (code : SequenceCode (loadLinked text 0) start emit)
    (image : Link.Image text) (h : Input domain w) (regs : HeadRegs w m t)
    (hit : Link.AtPC text domain s fuel (start+245) t (prepared w m)) :
    ∃ u, EmitCall w m u start ∧ Link.AtPC text domain s (fuel+5) emit u (prepared w m) := by
  have := h.top
  have := h.fits 2
  have := literalCount.fits w m
  have prepare := code.args rv t
  rw [regs.stack, regs.out, regs.count,
    show rv.plus (sp w) 96 = sp w+96 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (w 13) 0 = w 13 from Nat.mod_eq_of_lt (h.fits 13),
    show rv.plus (literalCount w m) 0 = literalCount w m from Nat.mod_eq_of_lt (by omega)] at prepare
  have args := hit.then_tail image (by decide) prepare
  have call := args.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨_, ?_, call⟩
  refine ⟨?_, rfl, regs.state, rfl, rfl, rfl⟩
  exact (((regs.toFixed.put (i := 12) (by decide) (by decide) _).put
    (i := 11) (by decide) (by decide) _).put (i := 13) (by decide) (by decide) _).put
      (i := 1) (by decide) (by decide) _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
