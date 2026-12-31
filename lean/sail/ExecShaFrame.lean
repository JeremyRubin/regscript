import ExecShaCompress
import Link.CallRegisters

/-! Update-call ownership. A source may point into read-only data, caller scratch or the input payload. The copy loop changes only the nested stack and context. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}
  {u : Registers} {p pc n k : Nat} {st : Extensions.StreamingSha.State} {xs ys : Bytes}

def Separate (sp ctx p n : Nat) :=
  p+n ≤ sp ∨ (sp+432 ≤ p ∧ p+n ≤ ctx) ∨ ctx+104 ≤ p

def Writes (sp ctx : Nat) (a m : RAM) :=
  ∀ i, (i < sp ∨ sp+432 ≤ i) → (i < ctx ∨ ctx+104 ≤ i) → a i = m i

theorem Writes.refl (m : RAM) : Writes sp ctx m m := fun _ _ _ => rfl

theorem Writes.trans (h : Writes sp ctx z a) (g : Writes sp ctx a m) :
    Writes sp ctx z m := fun j b c => (h j b c).trans (g j b c)

theorem Writes.src (same : Writes sp ctx a m) (frame : Space domain sp ctx)
    (safe : Separate sp ctx p xs.length) (read : SourceOp.Borrow domain m p xs) :
    SourceOp.Borrow domain a p xs := by
  have := frame.above
  unfold Separate at safe
  exact read.keep (fun i lo hi => same i (by omega) (by omega))

structure Context (domain : Nat → Prop) (m : RAM) (ctx : Nat)
    (st : Extensions.StreamingSha.State) : Prop where
  words : Stored m ctx st.words
  count : readLE m 8 (ctx+96) = st.count
  pending : SourceOp.Borrow domain m (ctx+32) st.pending
  used : st.pending.length = st.count % 64

theorem Context.keep (old : Context domain m ctx st)
    (same : ∀ i, ctx ≤ i → i < ctx+104 → a i = m i) : Context domain a ctx st := by
  have := old.used
  exact ⟨old.words.keep (fun j lo hi => same j lo (by omega)),
    (read_same _ _ (fun j lo hi => same j (by omega) (by omega))).trans old.count,
    old.pending.keep (fun j lo hi => same j (by omega) (by omega)), old.used⟩

structure Args (domain : Nat → Prop) (v : Registers) (pc : Nat) (m : RAM)
    (sp ctx p : Nat) (st : Extensions.StreamingSha.State) (xs : Bytes) : Prop where
  space : Space domain sp ctx
  link : v 1 = address pc
  stack : v 2 = sp+432
  context : v 10 = ctx
  input : v 11 = p
  length : v 12 = xs.length
  constants : Constants domain m
  state : Context domain m ctx st
  source : SourceOp.Borrow domain m p xs
  separate : xs ≠ [] → Separate sp ctx p xs.length
  bound : st.count + xs.length < 2^64

def Answer (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) (sp ctx : Nat) (st : Extensions.StreamingSha.State) :=
  Link.ThroughMemory text domain (fun back =>
    ∃ n t a, Link.AtPC text domain back n pc t a ∧ Preserved v t ∧
      Context domain a ctx st ∧ Writes sp ctx a m) s

structure Frame (domain : Nat → Prop) (v w : Registers) (pc sp ctx : Nat) (m : RAM) : Prop where
  space : Space domain sp ctx
  link : v 1 = address pc
  top : v 2 = sp+432
  stack : w 2 = sp
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (sp+x.2) = v x.1

theorem slots.inside : ∀ x ∈ slots, 328 ≤ x.2 ∧ x.2+8 ≤ 432 := by decide

theorem Frame.put (frame : Frame domain v w pc sp ctx m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Frame domain v (RV64.put w i x) pc sp ctx m := by
  refine ⟨frame.space, frame.link, frame.top, ?_, ?_, frame.stored⟩
  · have ne : 2 ≠ i := by rintro rfl; contradiction
    exact (if_neg ne).trans frame.stack
  intro j quiet ne outside
  have diff : j ≠ i := by rintro rfl; simp [quiet, outside] at ok
  exact (if_neg diff).trans (frame.fixed j quiet ne outside)

theorem Frame.same (frame : Frame domain v w pc sp ctx m)
    (stack : t 2 = w 2) (quiet : ∀ j, volatile j = false → j ≠ 2 → j ∉ slots.map Prod.fst → t j = w j)
    (same : ∀ j, sp+328 ≤ j → j < sp+432 → a j = m j) :
    Frame domain v t pc sp ctx a := by
  refine ⟨frame.space,frame.link,frame.top,stack.trans frame.stack,
    fun j q h u => (quiet j q h u).trans (frame.fixed j q h u),?_⟩
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (frame.stored x mem)

theorem Frame.preserved (frame : Frame domain v w pc sp ctx m)
    (regs : Restores w t) (same : ∀ j, sp+328 ≤ j → j < sp+432 → a j = m j) :
    Frame domain v t pc sp ctx a :=
  frame.same (regs 2 (by decide) rfl)
    (fun j q _ u => regs j (by rintro rfl; exact u (by decide)) q) same

theorem Frame.compressed (frame : Frame domain v w pc sp ctx m)
    (regs : Kept w t) (same : Local sp ctx a m) : Frame domain v t pc sp ctx a := by
  have := frame.space.above
  refine frame.same (regs 2 (by decide)) ?_ (fun j lo hi => same j (by omega) (by omega))
  intro j q _ u
  apply regs
  simp [volatile, slots, Static] at q u ⊢
  omega

theorem Code.leave (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+189) w a) (frame : Frame domain v w pc sp ctx a)
    (state : Context domain a ctx st) (writes : Writes sp ctx a m) :
    Answer text domain s v pc m sp ctx st := by
  have := frame.space.above
  have := frame.space.room
  have := frame.top
  have saved : ∀ x ∈ slots, x.2+8 ≤ 432 ∧ Mapped domain 8 (sp+x.2) ∧
      readLE a 8 (sp+x.2) = v x.1 := by
    intro x mem
    have := slots.inside x mem
    exact ⟨this.2, fun k lo hi => frame.space.stack k (by omega) (by omega), frame.stored x mem⟩
  obtain ⟨t, regs, _, exit⟩ := code.pop.run image hit
    (by rw [frame.stack,frame.top]) (by omega) frame.link
    (by decide) (by decide) (by decide) frame.fixed (by rw [frame.stack]; exact saved)
  exact .done ⟨_,t,a,exit,regs,state,writes⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
