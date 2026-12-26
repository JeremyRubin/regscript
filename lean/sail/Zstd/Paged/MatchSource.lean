import Zstd.Paged.MatchDestination

/-! A page choice alone does not authorize a read. The just-installed
    owner is compared against the requested logical source page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {text : List Nat} {start : Nat}

structure Selected (w t : Registers) (o : Output) (pos dist len : Nat) : Prop
    extends Active w t o dist len where
  cursor : t 10 = pos
  current : t 11 = o.page (pos/2048)
  source : t 12 = pos-dist
  index : t 13 = (pos-dist)/2048
  slot : t 14 = o.slot ((pos-dist)/2048)
  offset : t 20 = pos%2048

def ownerValue (o : Output) (m : RAM) (pos dist : Nat) :=
  readLE m 2 (o.owner ((pos-dist)/2048))

theorem RouteCode.selected (code : RouteCode (loadLinked text 0) start)
    (select : LookupCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+71) t m)
    (h : o.Layout domain) (st : o.Stored m) (live : pos < o.size) (prior : dist ≤ pos)
    (active : Active w t o dist len) (cursor : t 10 = pos) (current : t 11 = o.page (pos/2048))
    (offset : t 20 = pos%2048) :
    ∃ k r, Selected w r o pos dist len ∧ Link.AtPC text domain s k (start+91) r m := by
  have := h.limit
  have sub := hit.then_tail image (by decide) (code.src _ _)
  rw [active.distance,cursor,subWordSmall (by omega) prior] at sub
  obtain ⟨k,r,same,page,slot,go⟩ := select.select (l := .src) image sub h st
    active.output active.threshold rfl (show pos-dist < o.size by omega)
  refine ⟨k,r,⟨active.keep ?_,(same 10 (by decide)).trans cursor,(same 11 (by decide)).trans current,
    same 12 (by decide),page,slot,(same 20 (by decide)).trans offset⟩,go⟩
  intro j free
  simp at free
  rw [same j (by simp [Lookup.x]; omega),put,if_neg (by omega)]

theorem Selected.keep (sel : Selected w t o pos dist len)
    (same : ∀ j, j ∉ [15,16,19] → u j = t j) : Selected w u o pos dist len :=
  ⟨sel.toActive.keep (fun j free => same j (by simp at free; simp; omega)),
    (same 10 (by decide)).trans sel.cursor,(same 11 (by decide)).trans sel.current,
    (same 12 (by decide)).trans sel.source,(same 13 (by decide)).trans sel.index,
    (same 14 (by decide)).trans sel.slot,(same 20 (by decide)).trans sel.offset⟩

theorem RouteCode.guardOwner (code : RouteCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+91) t m)
    (h : o.Layout domain) (sel : Selected w t o pos dist len) :
    let ok := (pos-dist)/2048 = ownerValue o m pos dist
    ∃ r, Selected w r o pos dist len ∧ r 19 = (if ok then 1 else 0) ∧
      Link.AtPC text domain s (fuel+6) (if ok then start+97 else start+207) r m := by
  intro ok
  let i := (pos-dist)/2048
  let val := ownerValue o m pos dist
  have := h.recordTop
  have := o.slot_lt i
  have addr : rv.plus (source rv t 15) 24 = o.owner i := by
    change rv.plus (rv.plus (t 18) (rv.left (t 14) 1)) 24 = _
    rw [sel.output,sel.slot,twiceSmall (by unfold i at *; omega)]
    change ((o.ptr+2*o.slot i)%2^64+24)%2^64 = o.ptr+24+2*o.slot i
    omega
  refine ⟨check rv (source rv t) val,sel.keep ?_,?_,?_⟩
  · intro j free
    simp at free
    simp only [check,source,put,free,↓reduceIte]
  · change rv.ltU (rv.xor (t 13) val) 1 = _
    rw [sel.index,check.status]
  apply hit.then_segment image (by decide)
  rw [code.owner]
  dsimp only
  rw [addr]
  refine Link.Reaches.load (fun j l b => h.record j ?_ ?_)
    (show readLE m 2 (o.owner i) = val from rfl) ?_
  · unfold Output.owner at l; omega
  · unfold Output.owner at b; omega
  rw [sel.index]
  by_cases eq : i = val
  · rw [if_neg (show ¬i ≠ val from fun ne => ne eq),if_pos eq]
    exact Link.Reaches.tail _ _ _ _
  rw [if_pos eq,if_neg eq]
  exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
