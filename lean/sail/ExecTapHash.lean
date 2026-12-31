import ExecTapInvoke

/-! The complete compare-and-hash call preserves the bank, the program and all spill slots. Even when the node occupies the destination, both reads precede the overwrite. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 32768
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}

def Scratch (sp : Nat) (a m : RAM) :=
  ∀ j, j < sp-720 ∨ sp+168 ≤ j → a j = m j

theorem Scratch.refl (m : RAM) : Scratch sp m m := fun _ _ => rfl

theorem Scratch.trans (h : Scratch sp z a) (g : Scratch sp a m) : Scratch sp z m :=
  fun j away => (h j away).trans (g j away)

theorem Clean.restore (old : Clean w) (regs : Restores w t) : Clean t := by
  intro i far
  rw [regs i (by omega) (by simp [volatile]; omega)]
  exact old i far

structure Parent (domain : Nat → Prop) (sp : Nat) (m a : RAM) (w t : Registers)
    (first : Bool) (xs ys : Bytes) : Prop where
  kept : Held w t
  seed : t 18 = 0x1b9c4
  dest : t 25 = (if first then sp+33 else w 25)
  one : first = true → t 19 = 1
  size : t 10 = 32
  result : Span domain sp a (sp+33) (TapPath.parent xs ys)
  scratch : Scratch sp a m

theorem Code.parent (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (stream : Sha.Resume.Code (loadLinked text 0) sha update)
    (compress : Sha.Update.Code (loadLinked text 0) update)
    (space : Space domain sp) (ro : Constants domain m)
    (hit : Link.AtPC text domain s fuel 49155 w m)
    (clean : Clean w) (seed : first = false → w 18 = 0x1b9c4)
    (call : PairCall domain sp m w start p q xs ys first)
    (resume : ∀ back f t a, Link.AtPC text domain back f (hashPC start first) t a →
      Parent domain sp m a w t first xs ys → Link.ThroughMemory text domain post back) :
    Link.ThroughMemory text domain post s := by
  refine code.sort image space hit call ?_
  intro sorted _ t a next regs parts same
  have ptr := (regs 2 (by decide) rfl).trans call.ptr
  have tagAddr := fun h => (regs 18 (by decide) rfl).trans (seed h)
  have := space.below
  have data : Constants domain a := ro.keep (fun j lo => same j (by omega))
  obtain ⟨_,entered⟩ := code.invokeCall image next
  obtain ⟨args,tag,dest,one⟩ :=
    invoke.args space data entered (clean.restore regs) ptr tagAddr parts
  have ran := stream.run compress image entered args
  rw [compute call.left.size call.right.size] at ran
  refine Link.ThroughMemory.bind ran ?_
  rintro back ⟨f,u,z,last,saved,size,_,src,writes⟩
  have sptr : invoke start first t 2 = sp :=
    ((invoke.held start first t) 2 rfl (by decide) (by decide) (by decide) (by decide)).trans ptr
  have output : invoke start first t 16 = sp+33 := by
    have eq : rv.plus (t 2) 33 = sp+33 := by rw [ptr,space.addr (by decide)]
    cases first <;> exact eq
  dsimp only [Option.getD_some] at size src writes
  rw [output] at src
  have len := Tap.parent.size xs ys
  refine resume _ _ _ _ last ⟨?_,(saved 18 rfl).trans tag,?_,fun h => (saved 19 rfl).trans (one h),
    size.trans (parent.size _ _),⟨parent.size _ _,src,.inr (Nat.le_refl _)⟩,?_⟩
  · intro i quiet ne x y z
    exact (saved i quiet).trans ((invoke.held _ _ _).restore regs i quiet ne x y z)
  · rw [saved 25 rfl,dest,regs 25 (by decide) rfl]
  intro j away
  refine (writes j ?_ ?_).trans (same j (by omega))
  · unfold Sha.base; rw [sptr]; omega
  rw [output,len]; omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
