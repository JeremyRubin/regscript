import Zstd.Paged.MatchRouteState
import Zstd.Paged.MatchLookup

/-! Reuse a partially written page. On an arrival, choose a new slot
    and install its owner and pointer before checking the source. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Match

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u r v : Registers} {fuel pos dist len pc : Nat}

variable {text : List Nat} {start : Nat}

theorem RouteCode.destination (code : RouteCode (loadLinked text 0) start)
    (select : LookupCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+40) t m)
    (h : o.Layout domain) (st : o.Stored m) (atPos : o.At m pos)
    (live : pos < o.size) (active : Active w t o dist len) :
    ∃ k u, Active w u o dist len ∧ u 10 = pos ∧ u 11 = o.page (pos/2048) ∧
      u 20 = pos%2048 ∧ Link.AtPC text domain s k (start+71) u (o.install m pos) := by
  have := h.recordTop
  have := h.limit
  let a := put (put t 10 pos) 20 (pos%2048)
  have test : Link.AtPC text domain s (fuel+3)
      (if pos%2048 = 0 then start+45 else start+43) a m := by
    apply hit.then_segment image (by decide)
    rw [code.pos,active.output,show rv.plus o.ptr 8 = o.ptr+8 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun j l b => h.record j (by omega) (by omega)) atPos.position ?_
    dsimp only
    rw [show rv.mask pos 2047 = pos%2048 from Nat.and_two_pow_sub_one_eq_mod _ 11,
      show put (put t 10 pos) 20 (pos%2048) 20 = pos%2048 from rfl]
    split <;> exact Link.Reaches.tail _ _ _ _
  have first : Active w a o dist len := active.keep (by
    intro j free; simp at free; simp only [a,put,free,↓reduceIte])
  by_cases edge : pos%2048 = 0
  case neg =>
    rw [if_neg edge] at test
    refine ⟨fuel+5,put a 11 (o.page (pos/2048)),first.keep ?_,rfl,rfl,rfl,?_⟩
    · intro j free; simp at free; simp only [put,free,↓reduceIte]
    rw [Output.install,if_neg edge]
    apply test.then_segment image (k := 2) (by decide)
    rw [code.current,first.output,
      show rv.plus o.ptr 152 = o.ptr+152 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun j l b => h.record j (by omega) (by omega)) (atPos.current edge)
      (Link.Reaches.tail _ _ _ _)
  rw [if_pos edge] at test
  obtain ⟨k,r,same,page,slot,go⟩ :=
    select.select (l := .dest) image test h st first.output first.threshold rfl live
  have fields : Active w r o dist len := first.keep (by
    intro j free; apply same; simp [Lookup.x]; simp at free; omega)
  obtain ⟨owner,cur,keep⟩ := arrive.values h fields.output slot
  refine ⟨k+7,arrive rv r o.base,fields.keep ?_,(keep 10 (by decide)).trans (same 10 (by decide)),
    cur,(keep 20 (by decide)).trans (same 20 (by decide)),?_⟩
  · exact fun j free => keep j (by simp at free; simp; omega)
  change Link.AtPC text domain s k (start+64) r m at go
  apply go.then_segment image (by decide)
  rw [code.install,fields.output,show rv.plus o.ptr 0 = o.ptr from Nat.mod_eq_of_lt (by omega)]
  refine Link.Reaches.load (fun j l b => h.record j (by omega) (by omega)) st.base ?_
  dsimp only
  change r 11 = pos/2048 at page
  rw [owner,page,show rv.half (pos/2048) = pos/2048 from Nat.mod_eq_of_lt (by omega),
    show rv.plus o.ptr 152 = o.ptr+152 from Nat.mod_eq_of_lt (by omega),Output.install,if_pos edge]
  exact Link.Reaches.store rfl (Link.Reaches.store cur (Link.Reaches.tail _ _ _ _))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Match
