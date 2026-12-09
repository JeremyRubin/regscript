import RegScript.CSourceExecuteControl
import RegScript.NativeExecuteWindows

namespace RegScript.CSource.ExecuteControl
open Driver Step Native Native.Execute

private theorem Slots.ordinal {cells : Scratch} {hi fs ids} (stack : Slots cells hi fs ids)
    (i : Fin 4) (active : i.val < ids.length) :
    cells.ordinals i = ids.reverse[i.val]? := by
  induction stack with
  | nil => simp at active
  | branch f j idx slot isIf room parent ih => exact ih active
  | @loop limit fs ids f j idx slot live k ord ordIdx ordSlot outer stop body parent ih =>
    simp only [List.reverse_cons]
    by_cases last : i = k
    · subst i
      rw [ordSlot, List.getElem?_append_right (by simp [ordIdx])]
      simp [ordIdx]
    · have less : i.val < ids.length := by
        have ne : i.val ≠ k.val := fun eq => last (Fin.ext eq)
        simp only [List.length_cons] at active
        omega
      rw [List.getElem?_append_left (by simpa using less)]
      exact ih less

/-- An ordinal the layout walker needs for its target is initialized. The
lexical scope identifies the exact outer-to-inner slot used by the physical
rescanner without assigning values to inactive stack storage. -/
theorem ordinal_for_body {wire : Bytes} {c : Step.State μ} {s : Native.Execute.State}
    (rep : Rep c s) (windows : Windows wire s) (inside : s.pc < s.limit)
    (i : Fin 4) {lo hi : Nat} (body : AtDepth wire (i.val + 1) lo hi)
    (hit : lo ≤ s.pc ∧ s.pc < hi) :
    ∃ v, c.slots.ordinals i = some v ∧
      ((s.ordinals.map Nat.toUInt8).reverse[i.val]?).getD 0 = v := by
  have execDepth := windows.depth.head inside
  have scanDepth := body s.pc hit.1 hit.2
  cases rep with
  | @mk fs ids depth loops inLoop ordinal slots =>
    change lexicalDepth wire c.pos.toNat 0 wire.length = Native.Execute.loops fs at execDepth
    change lexicalDepth wire c.pos.toNat 0 wire.length = _ at scanDepth
    have count := slots.counts.1
    have live : i.val < ids.length := by omega
    have valid : i.val < ids.reverse.length := by simpa using live
    have eq := slots.ordinal i live
    dsimp only
    have restore : (ids.map UInt8.toNat).map Nat.toUInt8 = ids := by
      simp [Function.comp_def]
    rw [restore]
    refine ⟨ids.reverse[i.val], eq.trans (getElem?_pos ids.reverse i.val valid), ?_⟩
    rw [getElem?_pos ids.reverse i.val valid]
    rfl

end RegScript.CSource.ExecuteControl
