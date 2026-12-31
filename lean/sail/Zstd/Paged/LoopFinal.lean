import Zstd.Paged.LoopMemory

/-! A literal-only block and a sequence with no more commands use
    the same final emit call. The call preserves entropy state and
    cannot record a match in the planner. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Loop

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

variable {domain : Nat → Prop} {o : Output} {s : Cpu} {u r b t : Registers}
  {initial base seed m a z : RAM} {work room count k pc : Nat} {p rest : Pending}
  {out made : Zstd.Bytes} {stream : Zstd.SeqStream} {recent : Zstd.Recent}
  {cmd : Zstd.Command} {state : Zstd.SeqState} {steps : List ZstdBounds.Sequence}

theorem finalCall (drain : Drain.Runs) (h : Space domain u work o initial pc)
    (spills : Spills u base m) (stored : p.Stored domain (sp u) (u 10) work (u 11) (u 11+u 12) m)
    (history : o.History m seed (Zstd.memory out) out.size)
    (cap : out.size+p.count ≤ o.size) (entropy : Entropy domain u work m state)
    (call : Sequences.Emit u r p.count ZstdPC.block) (hit : Link.AtPC text domain s k ZstdPC.emit r m) :
    ThroughPages domain o.visit o.arg (Result domain u work o pc seed m out p.count
      (p.drain.map fun lit => (out ++ lit.data,state,[]))) s := by
  have start := drain (w := r) (pc := (ZstdPC.block+250)) (work := work) (lo := u 11)
    (hi := u 11+u 12) (sp := sp u) (p := p) (old := out) (o := o) (by rw [call.state]; exact h.area)
    (by rw [call.state]; exact stored) history cap
    (Route.fixedFits hit call.toFixed h.region.input.fits) call.stack call.link
    (call.output.trans h.ptr) call.literals call.count hit
  apply start.map
  rintro back pages ⟨k,t,z,same,path,away,result⟩
  unfold Literal.Outside Emit.sp at away
  rw [call.stack,call.literals] at away
  have hold : Route.Changes (sp u) o m z := fun i stack _ _ desc loc owners buf _ =>
    away i stack (by omega) loc owners buf
  have outside := routeOutside hold
  obtain ⟨b,fixed,status,done⟩ := zstdFinalAfterEmit (m := base) path h.region.input.toStack h.link
    (call.toFixed.keep same) (fun i lo hi => outside.spills h spills i lo hi)
  refine ⟨_,b,z,fixed,done,outside,?_⟩

  have stat := stable h hold
  cases final : p.drain with
  | none =>
    rw [final] at result
    exact status.trans result
  | some lit =>
    rw [final] at result
    obtain ⟨ok,size,hist,visits⟩ := result
    have recent := entropy.2.1
    have last : RecentAt domain z (u 10) state.recent.first state.recent.second state.recent.third := by
      refine ⟨recent.fits,recent.region,(read_same _ _ ?_).trans recent.one,
        (read_same _ _ ?_).trans recent.two,(read_same _ _ ?_).trans recent.three,
        recent.low,recent.mid,recent.high⟩
      all_goals exact fun i lo hi => stat.frame i (by omega) (by omega)
    refine ⟨status.trans ok,Nat.le_trans (Nat.le_of_eq size) cap,hist,⟨entropy.1.same
      (fun i l b => stat.frame i (by omega) b) (fun i l b => stat.table i l (by omega)),
      last,entropy.2.2⟩,visits,?_⟩
    intro enabled i inside
    have := h.area.last enabled
    have := h.area.record
    have := h.area.state
    have lastBuffer := h.area.layout.bufferLast enabled
    unfold Output.lastBytes at lastBuffer
    change readLE z 2 (o.last+2 * i) = readLE m 2 (o.last+2 * i)
    apply read_same
    exact fun j lo hi => away j (by omega) (by omega) (by omega) (by omega) (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Loop
