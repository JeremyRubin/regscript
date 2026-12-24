import WalkDequeRegisters

/-! Follow the production instructions up to memset and resume at
  the single machine-pointer store on every permitted host return. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t caller : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace : Nat}
  {program : List UInt8} {work : Work}

theorem DequeStart.spill (code : DequeStart (loadLinked text 0) site)
    (image : Link.Image text) (args : DequeCaller domain v caller pc)
    (entry : Ready s caller (ptr (site-365))) (ram : Covers s m domain) :
    Link.AtPC text domain s 14 (site-351) (pushedRegs rv caller) (dequeSaved v caller m) := by
  apply image.segment (by decide) entry ram
  rw [code.push]
  dsimp only
  rw [args.pushSP]
  have := args.top
  have := args.fits 2
  exact Link.Reaches.save (size := 2032) (by omega) dequeSlots.inside (Link.Reaches.tail _ _ _ _)

theorem DequeStart.clear (code : DequeStart (loadLinked text 0) site)
    (image : Link.Image text) (args : DequeCaller domain v caller pc)
    (hit : Link.AtPC text domain s fuel (site-351) (pushedRegs rv caller) (dequeSaved v caller m)) :
    Link.AtPC text domain s (fuel+21) 49153 (poolCall rv caller site) (dequeReader v caller m) := by
  obtain ⟨regs, _⟩ := args.pool site
  have sp (op : Alu) : poolArgs op (pushedRegs op caller) 20 = poolCall op caller site 20 := rfl
  have := args.fits 2
  have := args.top
  apply hit.then_segment image (by decide)
  rw [code.setup]
  dsimp only
  rw [sp, regs.base, Replay.direct_call code.call, code.link,
    show rv.plus (v 2+9728) 336 = v 2+10064 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) 344 = v 2+10072 from Nat.mod_eq_of_lt (by omega),
    show rv.plus (v 2+9728) 352 = v 2+10080 from Nat.mod_eq_of_lt (by omega)]
  iterate 3 refine Link.Reaches.store rfl ?_
  exact Link.Reaches.tail _ _ _ _

theorem DequeStart.begin (code : DequeStart (loadLinked text 0) site)
    (image : Link.Image text) (args : DequeCaller domain v caller pc)
    (entry : Ready s caller (ptr (site-365))) (ram : Covers s m domain) {post : Cpu → Prop}
    (resume : ∀ back t, Link.AtPC text domain back 1 (site-329) t (dequeInstalled v caller m) →
      PoolSetup v caller t → Link.ThroughFills text domain post back) :
    Link.ThroughFills text domain post s := by
  have run := code.clear image args (code.spill image args entry ram)
  obtain ⟨regs, dest, byte, length⟩ := args.pool site
  have := args.top
  have := args.low
  have := args.fits 2
  have call : Link.FillCall domain (poolCall rv caller site) (site-330) := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [dest, length, poolBase]; omega
    rw [dest, length, poolBase]
    exact fun k lo hi => args.stack k (by omega) (by omega)
  apply Link.ThroughFills.call run call
  intro back t ready covered same
  have live := regs.after same
  rw [dest, byte, length] at covered
  have := args.machine
  have := args.room
  apply resume back t _ live
  apply image.segment (by decide) ready covered
  rw [code.install, live.machine, live.pool,
    show rv.plus (v 10) 352 = v 10+352 from Nat.mod_eq_of_lt (by omega)]
  exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
