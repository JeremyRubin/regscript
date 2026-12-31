import ExecTapFinish

/-! Unify the identity path with an arbitrary nonempty prefix of the deque. Both paths use the same charged publication code. -/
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
  {id banks : Nat} {b : ReleaseDirectory.Bank}

open CSource.Charge WalkBatch WalkBatch.Preflight
variable {work : Work}

theorem Code.root (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text) (stream : Sha.Resume.Code (loadLinked text 0) sha update)
    (compress : Sha.Update.Code (loadLinked text 0) update)
    (hit : Link.AtPC text domain s fuel (startPC start depth) w m)
    (live : Active domain v w pc m d depth) (cursor : w 23 = idx) (size : w 10 = count)
    (node : Node domain (base v) m p xs)
    (data : Siblings domain (base v) m (v 10) d idx siblings)
    (ro : Constants domain m) (avail : readLE m 4 (d.row+12) = count)
    (small : count ≤ 520000) (short : depth ≤ 128) (enough : depth ≤ count)
    (len : siblings.length = depth)
    (resume : ∀ back f t a q, Link.AtPC text domain back f (start+182) t a →
      Final domain v t pc a d count depth (Deque.index idx depth d.cap) q
        (siblings.foldl TapPath.parent xs) →
      ((q = p ∧ siblings.foldl TapPath.parent xs = xs) ∨ q = base v+33) →
      Scratch (base v) a m → Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  subst depth
  cases siblings with
  | nil =>
    obtain ⟨t,next,current⟩ := code.zero image hit live cursor size small node
    have eq : Deque.index idx 0 d.cap = idx := by simp [Deque.index,data.inside]
    rw [← eq] at current
    exact resume _ _ _ _ _ next current (.inl ⟨rfl,rfl⟩) (.refl _)
  | cons ys rest =>
    have ready : Visit domain v w pc m d (rest.length+1) idx (rest.length+1) p xs true :=
      ⟨live,cursor,rfl,node,fun h => by contradiction⟩
    have positive : (ys::rest).length ≠ 0 := by simp
    rw [startPC,if_neg positive] at hit
    refine code.fold image stream compress hit ready data (by rw [List.length_cons] at short; omega)
      ro ?_
    intro back f t a next stored same
    have := data.rowHigh
    have value : readLE a 4 (d.row+12) = count :=
      (read_same _ _ (fun j lo hi => same j (by omega))).trans avail
    obtain ⟨u,done,current⟩ := code.nonzero image next stored (data.toTable.keep same) value small enough
    exact resume _ _ _ _ _ done current (.inr rfl) same

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
