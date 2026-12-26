import CellWriteShadowResume

/-! Run the complete preserved-register branch of rs_write_value.
  The sole imported call is skipped for an empty span. Its source
  does not need to be dereferenceable on that branch. -/
namespace RegScript.RV64.SailProof.CellWrite

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t r u : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc p n d fuel cell index workspace slot width shadow : Nat}
  {mask machine : Nat}
  {dirty dst src : Nat}

theorem ShadowCode.run
    (code : ShadowCode (loadLinked text 0) cell) (layout : Layout (loadLinked text 0) cell)
    (select : Select (loadLinked text 0) cell) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel cell v m)
    (args : Request domain v pc m machine d index p n mask)
    (data : Shadow domain v m machine d shadow dirty)
    (source : n ≠ 0 → Region domain v p n) (preserve : 2 ^ index &&& mask ≠ 0) :
    Link.ThroughMoves text domain
      (Wrote text domain v pc (shadowRAM (saved v m) d shadow index p n dirty)) s := by
  obtain ⟨_, active, bit, step⟩ := select.run layout image hit args
  rw [destination, if_neg preserve] at step
  have fields := data.savedFields args.toStack
  obtain ⟨w, ready, target, src, test⟩ := code.choose image step active bit fields.pointer
  by_cases zero : n = 0
  · subst n
    rw [if_pos rfl] at test
    have empty : Link.moveBytes (saved v m) (payload shadow index) p 0 = saved v m :=
      funext fun k => if_neg (by omega)
    rw [shadowRAM, empty]
    obtain ⟨_, held, one, done⟩ := ready.finish code layout image test args.small args.bound
      fields.storage fields.flags fields.separate
    exact .done ⟨_, _, held, one, done⟩
  rw [if_neg zero] at test
  obtain ⟨_, payload, atCopy⟩ := ready.addressOf code image test target src args.small fields.storage.room
  obtain ⟨_, call, atHost⟩ := payload.copy code image atCopy zero args.bound args.small
    (fields.slotRegion args.small args.bound) (source zero)
    (by have := fields.pool.room; omega)
  exact call.resume code layout image atHost fields args.small args.bound

theorem shadowRAM.source (small : index < 15) (bound : n ≤ 520)
    (apart : shadow+7830 ≤ d+1874 ∨ d+1876 ≤ shadow)
    (stack : Stack domain v pc) (source : n ≠ 0 → Region domain v p n)
    (i : Nat) (inside : i < n) :
    shadowRAM (saved v m) d shadow index p n dirty (payload shadow index + i) = m (p + i) := by
  have := (source (by omega)).outside
  rw [shadowRAM.bytes small bound apart _ inside]
  exact saved.keep stack.room (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.CellWrite
