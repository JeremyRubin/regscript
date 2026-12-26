import CellWriteResidentAddress

/-! One length store serves empty spans, memmove returns and successful
  external stores. It writes two bytes and unwinds the writer frame. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

theorem InWorkspace.restored (h : InWorkspace domain v w pc m workspace index n)
    (same : Restores w t) (keep : ∀ k, base v+8 ≤ k → k < v 2 → a k = m k) :
    InWorkspace domain v t pc a workspace index n :=
  ⟨(h.toFrame.move (.ofRestores same)).keep keep,
    (same 8 (by decide) rfl).trans h.len, (same 9 (by decide) rfl).trans h.reg,
    (same 18 (by decide) rfl).trans h.ws⟩

private theorem lengthAddress (storage : Region domain v workspace (3080+15*width))
    (small : index < 15) :
    rv.plus (rv.plus workspace (rv.left index 1)) 1036 = workspace+1036+2 * index := by
  have := storage.room
  simp only [rv, add, slli, Nat.shiftLeft_eq]
  omega

theorem InWorkspace.finish (h : InWorkspace domain v w pc m workspace index n)
    (code : ResidentCode (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (ready : Ready s w (ptr (cell+66))) (mem : Covers s m domain)
    (storage : Region domain v workspace (3080+15*width)) (small : index < 15) (bound : n ≤ 520) :
    Wrote text domain v pc (setLength m (workspace+1036) index n) s := by
  have keep (op : Alu) :
      Fixed w (lengthRegs op w (w 18)) ∧ lengthRegs op w (w 18) 9 = op.plus (w 18) (op.left (w 9) 1) :=
    ⟨((Fixed.refl w).put 9 _ (by decide)).put 9 _ (by decide), rfl⟩
  have step : Link.AtPC text domain s 3 (cell+69) (lengthRegs rv w (w 18))
      (setLength m (workspace+1036) index n) := by
    apply image.segment (by decide) ready mem
    rw [code.length]
    dsimp only
    have addr : rv.plus (lengthRegs rv w (w 18) 9) 1036 = workspace+1036+2 * index := by
      rw [(keep rv).2, h.ws, h.reg, lengthAddress storage small]
    rw [addr, h.len]
    refine Link.Reaches.store (show rv.half n = n from Nat.mod_eq_of_lt (by omega)) ?_
    exact Link.Reaches.tail _ _ _ _
  have frame := (h.toFrame.move (keep rv).1).storeHalf (lengthSlot storage small) n
  obtain ⟨_, held, one, done⟩ := frame.success layout image step
  exact ⟨_, _, held, one, done⟩

theorem InWorkspace.complete (h : InWorkspace domain v w pc m workspace index n)
    (code : ResidentCode (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (cell+66) w m)
    (storage : Region domain v workspace (3080+15*width)) (small : index < 15) (bound : n ≤ 520) :
    Wrote text domain v pc (setLength m (workspace+1036) index n) s := by
  obtain ⟨_, steps, ready, mem⟩ := hit
  obtain ⟨_, _, held, one, _, more, done⟩ := h.finish code layout image ready mem storage small bound
  exact ⟨_, _, held, one, _, steps.append more, done⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
