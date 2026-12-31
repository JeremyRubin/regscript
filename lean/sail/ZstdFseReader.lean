import ZstdFseDistribution
import ZstdFseReturn
import ZstdFseInit

/-! Execute read_fse from its linked entry. Reject through the actual
    return address, or commit the input cursor and transfer to build_fse.
    The instruction bound here starts at the return from memset. -/
namespace RegScript.RV64.SailProof.ZstdOp.Fse

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure ReaderInput (domain : Nat → Prop) (w : Registers) (m : RAM) : Prop where
  frame : Input domain w
  maxLog : w 13 ≤ 9
  alphabet : w 14 ≤ 53
  logOut : w 2 ≤ w 12
  fits : src w m + size w m < 2^64
  mapped : Mapped domain (size w m) (src w m)
  separate : w 2 ≤ src w m ∨ src w m + size w m ≤ sp w

structure BuilderInput (domain : Nat → Prop) (w : Registers) (m : RAM)
    (t z : Registers) (b : RAM) : Prop where
  initial : InitReady w m t
  state : LoopState domain w m z b (z 13)
  empty : z 19 = 0
  enough : 2 ≤ z 14
  trace : ∃ fields, Parsed domain w m z b t (initRAM w m) fields

def LateFailure (domain : Nat → Prop) (w : Registers) (m : RAM) :=
  ∃ t, InitReady w m t ∧
    (Aborted domain w m t (initRAM w m) ∨
      ∃ z b fields, z 13 ≤ w 14 ∧ z 14 < 2 ∧ Parsed domain w m z b t (initRAM w m) fields)

def LateResult (domain : Nat → Prop) (w : Registers) (m : RAM) (pc : Nat) (s : Cpu) :=
  ∃ n, n ≤ 7254 ∧
    ((∃ b, Returned domain s n pc w b 0 ∧
      (∀ i, i < sp w+14 ∨ sp w+120 ≤ i → b i = initRAM w m i) ∧ LateFailure domain w m) ∨
    ∃ t z b, BuilderInput domain w m t z b ∧
      Link.AtPC text domain s n ZstdPC.buildFse (buildRegs z ZstdPC.readFse) (committedInput z b))

variable {domain : Nat → Prop} {s : Cpu} {w t z : Registers} {m b : RAM} {pc fuel : Nat}

theorem BuilderInput.args (call : BuilderInput domain w m t z b) :
    let v := buildRegs z ZstdPC.readFse
    v 10 = w 11 ∧ v 11 = log w m ∧ v 12 = sp w+14 ∧ v 13 = z 13 ∧
      v 1 = address (ZstdPC.readFse+191) ∧ 2 ≤ z 13 ∧ z 13 ≤ w 14 := by
  have h := call.state
  have := h.nonzero
  have := call.enough
  have := h.count
  have := h.alphabet
  exact ⟨h.table,h.depth,congrArg (· + 14) h.fixed.stack,rfl,rfl,by omega,by omega⟩

theorem BuilderInput.cursor (call : BuilderInput domain w m t z b) :
    let a := committedInput z b
    readLE a 8 (w 10) = z 21 ∧ readLE a 8 (w 10+8) = z 9 ∧
    src w m < z 21 ∧ z 21 + z 9 = src w m + size w m := by
  have h := call.state
  have := h.fits
  have mem := committedInput.read (w := z) (m := b) (by omega) (by omega)
  rw [h.cursor] at mem
  exact ⟨mem.1,mem.2,h.consumed,h.endPtr⟩

theorem BuilderInput.normalized (call : BuilderInput domain w m t z b) :
    ∃ fields positive rare, Parsed domain w m z b t (initRAM w m) fields ∧
      ZstdFse.totals (2^log w m) fields = some (positive,rare) ∧
      positive + rare = 2^log w m ∧
      ∃ slots, ZstdFse.fill (log w m) positive rare = some slots ∧
        slots.Perm (List.range positive) := by
  have small := call.initial.small
  rw [call.initial.remaining] at small
  have limit : log w m ≤ 9 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (show 2^log w m ≤ 2^9 from small)
  obtain ⟨fields,trace⟩ := call.trace
  obtain ⟨positive,rare,total⟩ := trace.totals
  rw [call.initial.remaining] at total
  exact ⟨fields,positive,rare,trace,total,ZstdFse.totals_normalized total,
    (ZstdFse.read_fill_ok (by unfold log; omega) limit total).2⟩

theorem InitReady.run (ready : InitReady w m t) (h : ReaderInput domain w m)
    (link : w 1 = address pc) (nonempty : size w m ≠ 0)
    (hit : Link.AtPC text domain s 18 (ZstdPC.readFse+68) t (initRAM w m)) :
    LateResult domain w m pc s := by
  have entry := LoopState.initial h.frame ready h.alphabet nonempty h.fits h.mapped
  obtain ⟨n,off,z,b,steps,last,error | ⟨rfl,empty,state,trace⟩⟩ :=
    entry.distribution hit ready.live 54 (by omega)
  · obtain ⟨⟨bad,fixed,keep⟩,aborted⟩ := error
    exact ⟨18+n+15,by omega,.inl ⟨b,
      rejectLate h.frame link fixed (.ofLoop h.logOut keep) last bad,keep,t,ready,.inl aborted⟩⟩
  have finish := zstd_fse_store.finish verifier_image last
  split at finish
  · have fixed : Fixed w (put z 11 2) := state.fixed.afterRead
      (fun i _ ne _ _ _ _ _ _ _ => by rw [put,if_neg ne])
    obtain ⟨fields,parsed⟩ := trace
    exact ⟨18+n+2+15,by omega,.inl ⟨b,
      rejectLate h.frame link fixed (.ofLoop h.logOut state.keep) finish (.inl rfl),state.keep,t,ready,
      .inr ⟨z,b,fields,by rw [← state.alphabet]; exact state.count,by assumption,parsed⟩⟩⟩
  next enough =>
    have := h.frame.top
    have := h.frame.fits 2
    have := state.fixed.stack
    exact ⟨18+n+8,by omega,.inr ⟨t,z,b,⟨ready,state,empty,by omega,trace⟩,
      finish (by rw [state.cursor]; exact h.frame.bound) (by omega)⟩⟩

theorem zstdReadFse (h : ReaderInput domain w m) (hit : Link.AtPC text domain s fuel ZstdPC.readFse w m)
    (link : w 1 = address pc) :
    if size w m = 0 ∨ src w m = 0 ∨ w 13 < log w m then Rejected domain s fuel pc w m
    else Link.ThroughFills text domain (LateResult domain w m pc) s := by
  have init := zstdReadInit h.frame hit link h.maxLog (by
    intro nonempty _
    have := h.fits
    have := h.separate
    exact ⟨fun i lo hi => h.mapped i lo (by omega), by omega, by omega⟩)
  split
  · rw [if_pos (by assumption)] at init
    exact init
  rw [if_neg (by assumption)] at init
  apply init.map
  rintro back ⟨t,ready,start⟩
  exact ready.run h link (by omega) start

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Fse
