import ZstdBlockLength

/-! A repeated literal consumes one input byte independent of its
  expanded count. Both kinds must leave a sequence-count byte available
  after the payload. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def cost (w : Registers) (m : RAM) :=
  if kind (byte w m) = 0 then literalCount w m else 1
def used (w : Registers) (m : RAM) := width w m+cost w m
def prepared (w : Registers) (m : RAM) :=
  storeLE (sized w m) 8 (sp w+96) (w 11+width w m)

structure PayloadRegs (w : Registers) (m : RAM) (t : Registers) : Prop extends Common w m t where
  count : t 8 = literalCount w m
  next : t 9 = w 11+used w m
  left : t 18 = w 12-used w m

variable {domain : Nat → Prop} {text : List Nat} {s : Cpu} {w t : Registers}
  {m : RAM} {start emit fuel pc : Nat}

theorem prepared.scratch (w : Registers) (m : RAM) : Scratch w m (prepared w m) :=
  (sized.scratch w m).store (by omega) (by omega) _

theorem prepared.fields (h : Input domain w) (room : width w m ≤ w 12) :
    readLE (prepared w m) 8 (sp w+96) = w 11+width w m ∧
    readLE (prepared w m) 4 (sp w+104) = kind (byte w m) ∧
    readLE (prepared w m) 4 (sp w+108) = literalCount w m := by
  have := h.range
  have := literalCount.fits w m
  refine ⟨read_store _ _ _ _ (by omega), ?_, ?_⟩
  · refine Eq.trans (read_same (other := tagMem w m) _ _ ?_)
      (read_store _ _ _ _ (by unfold kind; omega))
    intro i lo hi
    unfold prepared sized sizeBase span
    split <;> repeat rw [store_outside _ _ _ _ _ (by omega)]
  refine Eq.trans (read_same (other := sized w m) _ _ ?_) (read_store _ _ _ _ (by omega))
  exact fun _ lo hi => store_outside _ _ _ _ _ (by omega)

theorem PlainCode.payloadRoom (code : PlainCode (loadLinked text 0) start)
    (image : Link.Image text) (regs : Common w m t) (count : t 8 = literalCount w m)
    (hit : Link.AtPC text domain s fuel (start+122) t (sized w m))
    (limit : literalCount w m ≤ w 14) :
    ∃ u, Common w m u ∧ u 8 = literalCount w m ∧ u 11 = cost w m ∧
      Link.AtPC text domain s (fuel+5)
        (if w 12-width w m < cost w m then start+502 else start+127) u (sized w m) := by
  have := literalCount.fits w m
  have test := code.limit rv t
  rw [regs.limit, count, if_neg (by omega)] at test
  have accepted := hit.then_tail image (by decide) test
  have step := code.kind rv t
  rw [regs.mode, count, show rv.plus (literalCount w m) 0 = literalCount w m from
    Nat.mod_eq_of_lt (by omega)] at step
  have actual : ∃ u, Common w m u ∧ u 8 = literalCount w m ∧ u 11 = cost w m ∧
      Link.AtPC text domain s (fuel+4) (start+126) u (sized w m) := by
    dsimp only at step
    split at step
    · rename_i raw
      have go := (accepted.then_tail image (by decide) step).weaken 1
      rw [show 1+(fuel+1+2) = fuel+4 by omega] at go
      rw [cost, if_pos raw]
      exact ⟨_, regs.assign 11 _ (by decide), count, rfl, go⟩
    rename_i rle
    have go := accepted.then_tail image (by decide) step
    rw [cost, if_neg rle]
    exact ⟨_, (regs.assign 11 _ (by decide)).assign 11 _ (by decide), count, rfl,
      go.then_tail image (by decide) (code.rle _ _)⟩
  obtain ⟨u, saved, len, bytes, atCheck⟩ := actual
  refine ⟨u, saved, len, bytes, ?_⟩
  apply atCheck.then_segment image (k := 1) (by decide)
  rw [code.check, saved.len, bytes]
  split <;> exact Link.Reaches.tail _ _ _ _

private theorem payloadValues (op : Alu) (t : Registers) :
    payload op t 9 = op.plus (t 16) (t 11) ∧ payload op t 18 = op.minus (t 12) (t 11) :=
  ⟨rfl, rfl⟩

private theorem advance (h : Input domain w) (room : used w m ≤ w 12)
    (regs : Common w m t) (count : t 8 = literalCount w m) (bytes : t 11 = cost w m) :
    PayloadRegs w m (payload rv t) := by
  have := h.range
  unfold used at room
  have keep := (regs.toFixed.put (i := 9) (by decide) (by decide) (rv.plus (t 16) (t 11))).put
    (i := 18) (by decide) (by decide) (rv.minus (t 12) (t 11))
  refine ⟨⟨keep, regs.state, regs.out, regs.limit, regs.mode, regs.data, regs.len⟩, count,
    (payloadValues rv t).1.trans ?_, (payloadValues rv t).2.trans ?_⟩
  · rw [regs.data, bytes, used, ← Nat.add_assoc]
    exact Nat.mod_eq_of_lt (by omega)
  rw [regs.len, bytes, subExact (by omega) (by omega), used]
  omega

theorem SequenceCode.take (code : SequenceCode (loadLinked text 0) start emit)
    (image : Link.Image text) (h : Input domain w) (room : used w m ≤ w 12)
    (regs : Common w m t) (count : t 8 = literalCount w m) (bytes : t 11 = cost w m)
    (hit : Link.AtPC text domain s fuel (start+127) t (sized w m)) :
    let u := payload rv t
    PayloadRegs w m u ∧ Link.AtPC text domain s (fuel+4)
      (if w 12-used w m = 0 then start+502 else start+131) u (prepared w m) := by
  have := h.top
  have := h.fits 2
  have next := advance h room regs count bytes
  refine ⟨next, ?_⟩
  apply hit.then_segment image (k := 4) (by decide)
  rw [code.data]
  dsimp only
  rw [regs.stack, regs.data, show rv.plus (sp w) 96 = sp w+96 from Nat.mod_eq_of_lt (by omega)]
  apply Link.Reaches.store rfl
  rw [next.left]
  split <;> exact Link.Reaches.tail _ _ _ _

theorem SequenceCode.payload (code : SequenceCode (loadLinked text 0) start emit)
    (entry : EntryCode (loadLinked text 0) start) (plain : PlainCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel start w m) (h : Input domain w)
    (raw : kind (byte w m) ≤ 1) (limit : literalCount w m ≤ w 14) (room : used w m < w 12) :
    ∃ u, PayloadRegs w m u ∧ Link.AtPC text domain s (fuel+53) (start+131) u (prepared w m) := by
  have bound : width w m ≤ w 12 := by unfold used at room; omega
  obtain ⟨r, regs, count, measured⟩ := plain.measure entry image hit h raw bound
  obtain ⟨t, kept, len, bytes, good⟩ := plain.payloadRoom image regs count measured limit
  rw [if_neg (by unfold used at room; omega)] at good
  obtain ⟨next, taken⟩ := code.take image h (Nat.le_of_lt room) kept len bytes good
  rw [if_neg (by omega)] at taken
  exact ⟨_, next, taken⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
