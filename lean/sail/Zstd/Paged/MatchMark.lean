import Zstd.Paged.MatchSource

/-! Once the owner guard has passed, a planning call records the
    destination page number at the source page's last-use index. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {text : List Nat} {start : Nat}

structure Prepared (w r : Registers) (o : Output) (pos dist len : Nat) : Prop
    extends Active w r o dist len where
  success : r 19 = 1
  current : r 11 = o.page (pos/2048)
  source : r 12 = pos-dist
  slot : r 14 = o.slot ((pos-dist)/2048)
  offset : r 20 = pos%2048

theorem Selected.prepared (sel : Selected w t o pos dist len) (status : t 19 = 1)
    (same : ∀ j, j ∉ [10,13,15] → r j = t j) : Prepared w r o pos dist len :=
  ⟨sel.toActive.keep (fun j free => same j (by simp at free; simp; omega)),
    (same 19 (by decide)).trans status,(same 11 (by decide)).trans sel.current,
    (same 12 (by decide)).trans sel.source,(same 14 (by decide)).trans sel.slot,
    (same 20 (by decide)).trans sel.offset⟩

theorem RouteCode.mark (code : RouteCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+97) t m)
    (h : o.Layout domain) (st : o.Stored m) (live : pos < o.size)
    (sel : Selected w t o pos dist len) (status : t 19 = 1) :
    ∃ k r, Prepared w r o pos dist len ∧
      Link.AtPC text domain s k (start+103) r (o.note m pos dist) := by
  let b := put t 15 o.last
  have := h.recordTop
  have := h.limit
  have read : Link.AtPC text domain s (fuel+2)
      (if o.last = 0 then start+103 else start+99) b m := by
    apply hit.then_segment image (by decide)
    rw [code.plan,sel.output,
      show rv.plus o.ptr 176 = o.ptr+176 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j l u => h.record j (by omega) (by omega)) st.last ?_
    split <;> exact Link.Reaches.tail _ _ _ _
  by_cases skip : o.last = 0
  · rw [if_pos skip] at read
    rw [Output.note,if_pos skip]
    refine ⟨_,b,sel.prepared status ?_,read⟩
    intro j free
    simp at free
    exact if_neg free.2.2
  rw [if_neg skip] at read
  have last := h.lastTop skip
  unfold Output.lastBytes at last
  have value : rv.half (note rv b 10) = pos/2048 := by
    change (t 10 >>> 11)%65536 = _
    rw [sel.cursor,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by omega)]
  have addr : rv.plus (note rv b 13) 0 = o.last+2*((pos-dist)/2048) := by
    change rv.plus (rv.plus o.last (rv.left (t 13) 1)) 0 = _
    rw [sel.index,twiceSmall (by omega)]
    change ((o.last+2*((pos-dist)/2048))%2^64+0)%2^64 = _
    omega
  refine ⟨fuel+6,note rv b,sel.prepared status ?_,?_⟩
  · intro j free
    simp at free
    simp only [b,note,put,free,↓reduceIte]
  apply read.then_segment image (k := 4) (by decide)
  rw [code.save,Output.note,if_neg skip]
  dsimp only
  rw [addr]
  exact Link.Reaches.store value (Link.Reaches.tail _ _ _ _)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
