import ExecTapCursor

/-! The first visit loads its node pointer from the operand descriptor. Later visits use the digest already resident in the frame. -/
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

theorem Code.siblingCall (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (visitPC start first) w m)
    (live : Visit domain v w pc m d depth idx n p xs first)
    (data : Siblings domain (base v) m (v 10) d idx (ys::siblings)) :
    ∃ f t, Link.AtPC text domain s f 49155 t m ∧
      Comparing domain v t pc m d depth idx n p start xs ys first := by
  have := data.rowFits
  have := data.poolFits
  have := data.stateFits
  have space := live.stack.space
  have firstField : rv.plus (v 10) 344 = v 10+344 := Nat.mod_eq_of_lt (by omega)
  have row : rv.plus d.row 0 = d.row := Nat.mod_eq_of_lt (by omega)
  have area : rv.plus d.pool 1584 = d.pool+1584 := Nat.mod_eq_of_lt (by omega)
  have field : Mapped domain 4 d.row := fun j lo hi => data.rowSpan j lo (by omega)
  obtain ⟨fst,snd,addr⟩ := data.address
  cases first
  · obtain ⟨rfl,seed,table,dest,width⟩ := live.iter rfl
    let r := siblingRegs rv w d.pool d.offset d.storage
    let t := put r 1 (address (start+143))
    have prep : Link.AtPC text domain s (fuel+10) (start+141) r m := by
      apply hit.then_segment image (by decide)
      rw [visitPC,if_neg (by decide),code.sibling,live.state,live.row,firstField,row]
      refine Link.Reaches.load data.stateSpan data.pool ?_
      refine Link.Reaches.load field data.offset ?_
      rw [area]
      exact Link.Reaches.load data.poolSpan data.storage (.tail _ _ _ _)
    have active : Active domain v t pc m d depth := by
      unfold t r siblingRegs
      iterate 11 refine Active.put ?_ _ _ (by decide)
      exact live.toActive
    have rhs : t 19 = d.ptr idx := by
      change rv.plus d.storage (rv.plus d.offset (rv.right (rv.left (w 23) 37) 32)) = _
      rw [live.index,snd]
    have left : t 10 = base v+33 := by
      change rv.plus (w 2) 33 = _
      rw [live.sp,space.addr (by decide)]
    have right : t 11 = d.ptr idx := by
      change rv.plus (t 19) 0 = _
      rw [rhs,addr]
    exact ⟨_, t, prep.then_tail image (by decide) (Replay.direct_call code.compare _),
      active,live.index,live.left,
      ⟨live.node.toSpan,data.head,active.sp,table,rhs,width,rfl,left,right,rfl,
        live.node.ptr,live.node.width⟩,fun _ => ⟨seed,dest,width⟩⟩
  let r := firstRegs rv w d.pool d.offset d.storage p
  let t := put r 1 (address (start+88))
  have prep : Link.AtPC text domain s (fuel+12) (start+86) r m := by
    apply hit.then_segment image (by decide)
    rw [visitPC,if_pos rfl,code.first,live.state,live.row,firstField,row,live.sp,space.addr (by decide)]
    refine Link.Reaches.load data.stateSpan data.pool ?_
    refine Link.Reaches.load field data.offset ?_
    rw [area]
    refine Link.Reaches.load data.poolSpan data.storage ?_
    exact Link.Reaches.load (space.slot (by decide)) live.node.ptr (.tail _ _ _ _)
  have active : Active domain v t pc m d depth := by
    unfold t r firstRegs
    iterate 13 refine Active.put ?_ _ _ (by decide)
    exact live.toActive
  have rhs : t 18 = d.ptr idx := by
    change rv.plus (rv.plus d.storage d.offset) (rv.right (rv.left (w 23) 37) 32) = _
    rw [live.index,fst]
  have right : t 11 = d.ptr idx := by
    change rv.plus (t 18) 0 = _
    rw [rhs,addr]
  have table : t 24 = base v+16 := by
    change rv.plus (w 2) 16 = _
    rw [live.sp,space.addr (by decide)]
  exact ⟨_, t, prep.then_tail image (by decide) (Replay.direct_call code.firstCompare _),
    active,live.index,live.left,
    ⟨live.node.toSpan,data.head,active.sp,table,rhs,rfl,rfl,rfl,right,rfl,
      live.node.ptr,live.node.width⟩,fun h => by contradiction⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
