import ExecHashPathLevel

/-! The leaf and each level publish the same current-node descriptor.
  The compiled exits differ in where they recover the output pointer. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start fuel index width size depth h : Nat}

def pathPublish (v : Registers) (m : RAM) (size : Nat) :=
  storeLE (storeLE m 8 (base v+104) (base v+32)) 8 (base v+112) size

theorem pathPublish.keep {j : Nat} (away : j < base v+104 ∨ base v+120 ≤ j) :
    pathPublish v m size j = m j := by
  unfold pathPublish
  rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ (by omega)]

theorem pathPublish.words (stack : Stack domain v pc) (bound : size ≤ 32) (m : RAM) :
    readLE (pathPublish v m size) 8 (base v+104) = base v+32 ∧
    readLE (pathPublish v m size) 8 (base v+112) = size := by
  have := stack.top
  have := stack.fits 2
  unfold pathPublish
  exact ⟨(Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans (read_store _ _ _ _ (by omega)),
    read_store _ _ _ _ (by omega)⟩

theorem PathLoopCode.next (code : PathLoopCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s w (ptr (start+469))) (cover : Covers s m domain)
    (live : PathLevel domain v w pc m index width size depth h) (bound : h ≤ 127) :
    ∃ t, PathLevel domain v t pc (pathPublish v m size) index width size depth (h+1) ∧
      Link.AtPC text domain s 4 (if h+1 ≠ depth+1 then start+426 else start+473)
        t (pathPublish v m size) := by
  have := live.stack.top
  have := live.stack.fits 2
  have frame : Frame domain v w pc (pathPublish v m size) :=
    live.toFrame.keep (.refl _) (fun j lo hi => pathPublish.keep (by omega))
  refine ⟨put w 26 (h+1), ⟨frame.put 26 _ (by decide), live.machine, live.dst, live.len,
    live.idx, live.levels, live.endByte, live.current, live.stop, live.before, live.sibling,
    rfl, live.levelByte⟩, ?_⟩
  apply image.segment (by decide) ready cover
  rw [code.advance,live.height,live.sp,live.current,live.len,live.stop,
    show rv.plus h 1 = h+1 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 104 = base v+104 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 112 = base v+112 from Nat.mod_eq_of_lt (by omega)]
  iterate 2 refine Link.Reaches.store rfl ?_
  change Link.Reaches _ (if h+1 ≠ depth+1 then _ else _) _ _
  split <;> exact Link.Reaches.tail _ _ _ _

theorem PathLoopCode.afterLeaf (code : PathLoopCode (loadLinked text 0) start)
    (image : Link.Image text) (ready : Ready s w (ptr (start+498))) (cover : Covers s m domain)
    (live : PathLive domain v w pc m index width size depth) (cur : w 22 = base v+32) :
    PathLive domain v w pc (pathPublish v m size) index width size depth ∧
      Link.AtPC text domain s 3 (if depth ≠ 0 then start+417 else start+501)
        w (pathPublish v m size) := by
  have := live.stack.top
  have := live.stack.fits 2
  refine ⟨⟨live.toFrame.keep (.refl _) (fun j lo hi => pathPublish.keep (by omega)),
    live.machine,live.dst,live.len,live.idx,live.levels,live.high⟩, ?_⟩
  apply image.segment (by decide) ready cover
  rw [code.leaf,live.sp,cur,live.len,live.levels,
    show rv.plus (base v) 104 = base v+104 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (base v) 112 = base v+112 from Nat.mod_eq_of_lt (by omega)]
  iterate 2 refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
