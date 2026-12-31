import ExecShaResumeCode
import ExecShaRun

/-! Resume owns 288 bytes, with 432 more bytes below for its nested update. All state reads precede any output, permitting exact in-place continuation. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}

structure Stack (domain : Nat → Prop) (v : Registers) (pc sp : Nat) : Prop where
  top : v 2 = sp+288
  fits : v 2 < 2^64
  link : v 1 = address pc
  below : 0x1bbc0+432 ≤ sp
  mapped : Mapped domain 720 (sp-432)

theorem Stack.baseAddr (stack : Stack domain v pc sp) : Sha.base v = sp-432 := by
  unfold Sha.base
  rw [stack.top]
  omega

theorem Stack.addr (stack : Stack domain v pc sp) {n : Nat} (ok : n ≤ 288) :
    rv.plus sp n = sp+n := by
  have := stack.top
  have := stack.fits
  exact Nat.mod_eq_of_lt (by omega)

theorem Stack.here (stack : Stack domain v pc sp) : Mapped domain 288 sp := by
  have := stack.below
  exact fun j lo hi => stack.mapped j (by omega) (by omega)

theorem Stack.nested (stack : Stack domain v pc sp) :
    Update.Space domain (sp-432) (sp+72) := by
  have := stack.top
  have := stack.fits
  have := stack.below
  exact ⟨fun j lo hi => stack.mapped j lo (by omega),by omega,by omega,by omega,
    fun j lo hi => stack.here j (by omega) (by omega)⟩

def Writes (sp : Nat) (a m : RAM) :=
  ∀ i, i < sp-432 ∨ sp+288 ≤ i → a i = m i

theorem Writes.refl (m : RAM) : Writes sp m m := fun _ _ => rfl

theorem Writes.trans (h : Writes sp z a) (g : Writes sp a m) :
    Writes sp z m := fun j b => (h j b).trans (g j b)

theorem Writes.ro (same : Writes sp a m) (stack : Stack domain v pc sp)
    (constants : Constants domain m) : Constants domain a :=
  Update.constantsKeep constants (p := sp-432) (by have := stack.below; omega)
    (fun j lo => same j (.inl lo))

theorem Writes.keep (same : Writes sp a m) (stack : Stack domain v pc sp)
    (outside : Outside v p xs.length) (src : SourceOp.Borrow domain m p xs) :
    SourceOp.Borrow domain a p xs := by
  unfold Outside at outside
  rw [stack.top,stack.baseAddr] at outside
  exact src.keep (fun j lo hi => same j (by omega))

theorem slots.inside : ∀ x ∈ slots, 184 ≤ x.2 ∧ x.2+8 ≤ 288 := by decide

structure Frame (domain : Nat → Prop) (v w : Registers) (pc sp : Nat) (m : RAM) : Prop where
  stack : Stack domain v pc sp
  ptr : w 2 = sp
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE m 8 (sp+x.2) = v x.1

theorem Frame.put (frame : Frame domain v w pc sp m) (i x : Nat)
    (ok : volatile i = true ∨ i ∈ slots.map Prod.fst) :
    Frame domain v (RV64.put w i x) pc sp m := by
  refine ⟨frame.stack, ?_, ?_, frame.stored⟩
  · have ne : 2 ≠ i := by rintro rfl; contradiction
    exact (if_neg ne).trans frame.ptr
  intro j quiet ne outside
  have diff : j ≠ i := by rintro rfl; simp [quiet, outside] at ok
  exact (if_neg diff).trans (frame.fixed j quiet ne outside)

theorem Frame.resume (frame : Frame domain v w pc sp m)
    (regs : Restores w t) (same : ∀ j, sp+184 ≤ j → j < sp+288 → a j = m j) :
    Frame domain v t pc sp a := by
  refine ⟨frame.stack,(regs 2 (by decide) rfl).trans frame.ptr,?_,?_⟩
  · intro j quiet ne outside
    exact (regs j (by rintro rfl; exact outside (by decide)) quiet).trans
      (frame.fixed j quiet ne outside)
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun j lo hi => same j (by omega) (by omega))).trans (frame.stored x mem)

theorem Frame.keep (frame : Frame domain v w pc sp m)
    (same : ∀ j, sp+184 ≤ j → j < sp+288 → a j = m j) :
    Frame domain v w pc sp a := frame.resume (fun _ _ _ => rfl) same

theorem Code.leave (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+253) w a)
    (frame : Frame domain v w pc sp a) {out : Option Bytes}
    (len : w 10 = (out.getD []).length) (bound : (out.getD []).length ≤ 103)
    (output : SourceOp.Borrow domain a (v 16) (out.getD []))
    (writes : ∀ i, (i < sp-432 ∨ sp+288 ≤ i) →
      (i < v 16 ∨ v 16+(out.getD []).length ≤ i) → a i = m i) :
    Answer text domain s v pc m out := by
  have stored : ∀ x ∈ slots, x.2+8 ≤ 288 ∧ Mapped domain 8 (sp+x.2) ∧
      readLE a 8 (sp+x.2) = v x.1 := by
    intro x mem
    have := slots.inside x mem
    exact ⟨this.2,fun j lo hi => frame.stack.here j (by omega) (by omega),frame.stored x mem⟩
  obtain ⟨t,regs,n,exit⟩ := code.pop.run image hit
    (by rw [frame.ptr,frame.stack.top]) frame.stack.fits frame.stack.link
    (by decide) (by decide) (by decide) frame.fixed (by rw [frame.ptr]; exact stored)
  refine .done ⟨_,t,a,exit,regs,n.trans len,bound,output,?_⟩
  rw [frame.stack.baseAddr,frame.stack.top]
  exact writes

theorem Code.fail (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+252) w a)
    (frame : Frame domain v w pc sp a) (writes : Writes sp a m) (fits : v 16 < 2^64) :
    Answer text domain s v pc m none := by
  have next := hit.then_tail image (by decide) (code.failed rv _)
  have empty : SourceOp.Borrow domain a (v 16) [] :=
    ⟨fits,fun i lo hi => by simp only [List.length_nil] at hi; omega,by simp⟩
  exact code.leave image next (frame.put 10 (rv.plus 0 0) (by decide))
    rfl (by decide) empty (fun j free _ => writes j free)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
