import WalkArenaCursorCall

/-! Expose a common continuation with the cursor ages cleared and
  the bank storage pointer installed. Only nonempty cursor arrays
  require a memset call. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}

variable {owner storage : Nat} {post : Cpu → Prop}

private theorem arenaStore (args : TableArgs domain v w) (saved : Restores w t)
    (ptr : w 22 = storage) :
    rv.plus (t 20) 40 = v 2+9768 ∧ t 22 = storage := by
  have := args.state
  have := args.stack.room
  rw [saved 20 (by decide) rfl, args.baseAddress, saved 22 (by decide) rfl, ptr]
  exact ⟨Nat.mod_eq_of_lt (by omega), rfl⟩

theorem CursorCode.install (code : CursorCode (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width)
    (hit : Link.AtPC text domain s fuel (site+179) w m)
    (args : TableArgs domain v w) (regs : ArenaRegs w workspace count)
    (small : count ≤ 255) (base : w 22 = storage)
    (resume : ∀ back steps t, Link.AtPC text domain back steps (site+187) t
      (storageRAM v m workspace count storage) → Restores w t → Link.ThroughFills text domain post back) :
    Link.ThroughFills text domain post s := by
  obtain ⟨r, step, same, dest⟩ := code.point image space hit args regs
  split at step
  · rename_i empty
    obtain ⟨slot, value⟩ := arenaStore args same base
    apply resume s (fuel+3+1) r _ same
    rw [storageRAM, empty, clearedAges.empty]
    apply step.then_segment image (by decide)
    rw [code.storage, slot, value]
    exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  obtain ⟨_, jump, call, abi, ptr, byte, amount⟩ :=
    code.transfer image space step dest (regs.after same).cursors small
  apply Link.ThroughFills.call jump call
  intro back t ready ram saved
  rw [ptr, byte, amount] at ram
  have keep := composeSaved same (composeSaved abi saved)
  obtain ⟨slot, value⟩ := arenaStore args keep base
  apply resume back 1 t _ keep
  apply image.segment (by decide) ready ram
  rw [code.storage, slot, value]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

theorem storageRAM.keep {k : Nat}
    (ages : k < v 2+9752 ∨ v 2+9760 ≤ k)
    (arena : k < v 2+9768 ∨ v 2+9776 ≤ k)
    (cells : k < workspace+16 ∨ workspace+16+4*count ≤ k) :
    storageRAM v m workspace count storage k = m k := by
  rw [storageRAM, store_outside _ _ _ _ _ (by omega), clearedAges, Link.fillBytes,
    if_neg (by omega), agesRAM, store_outside _ _ _ _ _ (by omega)]

theorem AtStorage.initialize
    (live : AtStorage text domain s v caller pc m m site workspace count owner storage)
    (code : CursorCode (loadLinked text 0) site) (image : Link.Image text)
    (space : ArenaSpace domain v workspace slots width) (small : count ≤ 255)
    (resume : ∀ back steps t, Link.AtPC text domain back steps (site+187) t
      (storageRAM v m workspace count storage) → TableArgs domain v t →
      DequeFrame domain v t caller pc (storageRAM v m workspace count storage) →
      t 9 = owner → Link.ThroughFills text domain post back) :
    Link.ThroughFills text domain post s := by
  obtain ⟨_, _, hit, args, frame, regs, owned, base⟩ := live.active
  apply code.install image space hit args regs small base
  intro back steps t step same
  have := space.safe.1
  have := space.headerSize
  apply resume back steps t step (args.restored same step) _ ((same 9 (by decide) rfl).trans owned)
  exact (frame.steady (.ofRestores same)).keepSpills
    (fun k lo hi => storageRAM.keep (by omega) (by omega) (by omega))

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
