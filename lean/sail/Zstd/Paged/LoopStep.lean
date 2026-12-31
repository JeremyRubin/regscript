import Zstd.Paged.LoopNext

/-! Rejected fields exit before output. A resolved zero offset
    still enters the selector, where neither copy path can succeed. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

theorem advance (route : Route.Runs) (h : Space domain u work o initial pc)
    (mem : Active domain u work o base seed m stream p out room recent)
    (regs : LoopRegs u b work room (Tables.project stream))
    (live : 0 < stream.count) (hit : Link.AtPC text domain s k (ZstdPC.block+958) b m) :
    ThroughPages domain o.visit o.arg
      (Progress domain u work o pc base seed m stream p out room recent) s := by
  have small := mem.fit
  have step := Iter.step hit h.region mem.valid mem.indices mem.bounds mem.size live mem.count
    (by omega) mem.positive regs mem.slots
  rcases step with ⟨bad,rejected⟩ | ⟨cmd,eq,prepared⟩
  · refine .done (.inl ⟨?_,failure h mem.spills rejected (fun _ _ _ _ _ _ _ => rfl) seed out p.count []⟩)
    rw [decode.cons _ _ _ _ _ _ live]
    change request stream p room recent = none at bad
    rw [bad]
    rfl
  obtain ⟨_,fits,minimum,limit,_,t,a,decoded,slots,spill,keep,here⟩ := prepared
  change request stream p room recent = _ at eq
  apply (route (mem.input h decoded keep fits minimum limit here) here).map
  rintro back pages ⟨r,z,same,hold,reply⟩
  rw [decoded.stack] at hold
  have after := decoded.keep same
  cases ok : Route.run o p out cmd.step with
  | none =>
    rw [ok] at reply
    obtain ⟨_,stop⟩ := reply
    refine .inl ⟨?_,failure h mem.spills ⟨_,r,after.toFixed,.inl stop⟩
      ((iterationOutside o keep).trans (routeOutside hold)) seed out p.count pages⟩
    rw [decode.cons _ _ _ _ _ _ live,eq]
    split
    · rfl
    simp only [bind,Option.bind_some,ok,Option.bind_none]
  | some pair =>
    obtain ⟨made,rest⟩ := pair
    rw [ok] at reply
    obtain ⟨go,size,stored,history,events,marked⟩ := reply
    rw [decoded.stack,decoded.frame] at stored
    have positive : cmd.step.distance ≠ 0 := by
      intro zero
      rw [Route.zero _ _ _ zero] at ok
      contradiction
    rw [if_neg positive] at eq
    exact success h mem live eq ok after slots spill keep hold go size stored history events marked

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
