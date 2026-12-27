import WalkLoopStore

/-! Return through the linked epilogue after pushing a valid REPEAT. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure LoopStep (text : List Nat) (start reader : Nat) : Prop
    extends LoopEntry text start reader where
  fee : Fee (loadLinked text 0) start
  push : PushLoop (loadLinked text 0) start
  resume : Resume (loadLinked text 0) start

def loopPushRAM (v : Registers) (len n j : Nat) (x : Prefix) (ord : UInt8) (m : RAM) :=
  narrow v n j (x.stop len) (activateLoop v j (saveLoop v len n x ord m))

variable {domain : Nat → Prop} {v w t : Registers} {pc p len start reader n j fuel : Nat}
  {m : RAM} {s : Cpu} {text : List Nat} {x : Prefix} {ord : UInt8}

theorem loopPushRAM.outside (small : n < 36) (limited : j < 4) (i : Nat)
    (state : i < v 12 ∨ v 12+472 ≤ i) (machine : i < v 10+64 ∨ v 10+66 ≤ i) :
    loopPushRAM v len n j x ord m i = m i := by
  rw [loopPushRAM, narrow.outside i (by omega) (by omega),
    activateLoop.outside i (by omega) machine, saveLoop.outside i (by omega)]

private theorem LoopStep.finish (code : LoopStep text start reader)
    (hit : Link.AtPC text domain s fuel (start+439) t (loopPushRAM v len n j x ord m))
    (frame : Frame domain v pc w m) (keep : Restores w t)
    (stack : Stack domain v) (machine : Ordinals v) (small : n < 36) (limited : j < 4) :
    More text domain s v pc (loopPushRAM v len n j x ord m) := by
  have step := hit.then_tail code.leaf.toImage (by decide) (code.resume.more rv t)
  have done : Restores w (put t 10 (rv.plus 0 3)) := by
    intro i ne quiet
    rw [put, if_neg (by rintro rfl; contradiction)]
    exact keep i ne quiet
  have := stack.apart
  have := machine.stack
  have := frame.top
  have := frame.sp
  obtain ⟨u, abi, status, back⟩ := frame.finish code.pop code.leaf.toImage step done
    (fun i lo hi => loopPushRAM.outside small limited i (by omega) (by omega))
  exact ⟨_, u, abi, status, back⟩

private theorem LoopStep.stores (code : LoopStep text start reader)
    (hit : Link.AtPC text domain s fuel (start+294) w m)
    (frame : Frame domain v pc w m) (regs : PushRegs v len n x ord w)
    (stack : Stack domain v) (machine : Ordinals v) (small : n < 36) (limited : j < 4)
    (fits : len < 2^32) (stop : x.stop len ≤ len)
    (depth : readLE m 4 (v 12+460) = n) (count : readLE m 4 (v 12+464) = j) :
    More text domain s v pc (loopPushRAM v len n j x ord m) := by
  have save := code.push.store code.leaf.toImage hit regs stack small fits stop count
  obtain ⟨_, u, keep, rd, end_, ready⟩ :=
    code.push.activate code.leaf.toImage save regs stack limited machine.room
  have fields := reloadDepths (len := len) (ord := ord) (x := x) machine small limited depth count
  have last := code.push.deepen code.leaf.toImage ready rd end_ (Nat.lt_of_le_of_lt stop fits)
    stack small limited fields.1 fields.2
  have complete := last.then_tail code.leaf.toImage (by decide) (code.push.complete _)
  apply code.finish complete frame _ stack machine small limited
  intro i ne q
  have temp : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at q; omega
  simp only [put, temp, ↓reduceIte]
  exact (deeper_kept u n j i ne q).trans (keep i ne q)

theorem LoopStep.enter (code : LoopStep text start reader)
    (state : Admitted text domain s start pc p len v x m)
    (caller : Caller domain v pc p len) (stack : Stack domain v) (machine : Ordinals v)
    (small : n < 36) (limited : j < 4) (fits : len < 2^32)
    (depth : readLE m 4 (v 12+460) = n) (count : readLE m 4 (v 12+464) = j)
    (mapped : Mapped domain 1 (v 10+64)) (outer : readLE m 1 (v 10+64) = ord.toNat) :
    More text domain s v pc (loopPushRAM v len n j x ord m) := by
  obtain ⟨_, u, body, addr, mode, hit⟩ := state
  have loc := code.push.located code.leaf.toImage hit body addr mode stack depth machine.room mapped outer
  obtain ⟨frame, regs⟩ := body.location addr mode stack small ord
  obtain ⟨_, t, live, fields, next⟩ :=
    code.push.prepare code.leaf.toImage loc frame regs body.last caller
  exact code.stores next live fields stack machine small limited fits body.stop depth count

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
