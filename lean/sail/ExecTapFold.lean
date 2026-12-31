import ExecTapRepeat

/-! Exactly one comparison and tagged hash per consumed sibling. The cursor is advanced modulo capacity, even when the supplied depth reaches the last slot. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}
  {row storage offset : Nat}
  {d : Ring}

theorem Code.level (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (stream : Sha.Resume.Code (loadLinked text 0) sha update)
    (compress : Sha.Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (visitPC start first) w m)
    (live : Visit domain v w pc m d depth idx (n+1) p xs first)
    (data : Siblings domain (base v) m (v 10) d idx (ys::siblings))
    (short : n < 128) (ro : Constants domain m)
    (resume : ∀ back f t a, Link.AtPC text domain back f (afterPC start n) t a →
      Stored domain v t pc a d depth (successor idx d.cap) n (TapPath.parent xs ys) →
      Scratch (base v) a m → Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  obtain ⟨_,q,call,ready⟩ := code.siblingCall image hit live data
  refine code.parent image stream compress live.stack.space ro call ready.clean
    (fun h => (ready.iter h).1) ready.call ?_
  intro back f t a next out
  have same := (commit.keep (m := a) (sp := base v)).trans out.scratch
  cases first
  · obtain ⟨done,current⟩ := code.moreNext image next ready data.toTable data.inside short out
    exact resume _ _ _ _ done current same
  obtain ⟨_,_,done,current⟩ := code.firstNext image next ready data.toTable data.inside short out
  exact resume _ _ _ _ done current same

theorem Code.fold (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (stream : Sha.Resume.Code (loadLinked text 0) sha update)
    (compress : Sha.Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (visitPC start first) w m)
    (live : Visit domain v w pc m d depth idx (siblings.length+1) p xs first)
    (data : Siblings domain (base v) m (v 10) d idx (ys::siblings))
    (short : siblings.length < 128) (ro : Constants domain m)
    (resume : ∀ back f t a, Link.AtPC text domain back f (start+177) t a →
      Stored domain v t pc a d depth (Deque.index idx (siblings.length+1) d.cap) 0
        ((ys::siblings).foldl TapPath.parent xs) →
      Scratch (base v) a m → Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  induction siblings generalizing first m w s fuel idx xs ys p with
  | nil =>
    refine code.level image stream compress hit live data short ro ?_
    intro back f t a next stored same
    have eq : Deque.index idx 1 d.cap = successor idx d.cap := by
      have := data.inside
      unfold Deque.index successor
      split <;> split <;> omega
    rw [← eq] at stored
    exact resume _ _ _ _ next stored same
  | cons y rest ih =>
    refine code.level image stream compress hit live data short ro ?_
    intro back f t a next stored same
    have := data.enough
    have := live.stack.space.below
    have more : (y::rest).length ≠ 0 := by simp
    rw [afterPC,if_neg more] at next
    refine ih next (stored.next more) (data.tail same)
      (by rw [List.length_cons] at short; omega) (ro.keep (fun j lo => same j (by omega))) ?_
    intro done g u z exit current final
    rw [shift (idx := idx) (i := rest.length+1) (by simpa only [List.length_cons] using data.enough)] at current
    exact resume _ _ _ _ exit current (final.trans same)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
