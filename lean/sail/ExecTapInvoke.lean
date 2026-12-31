import ExecTapSort

/-! Invoke the verified SHA continuation for one sorted pair. The output may overwrite the current node only once both descriptors have been consumed. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Tap

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

open Verifier Extensions

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc fuel start byte operand word sha update writer : Nat}
  {sp machine pool idx p q n i : Nat} {xs ys : Bytes}
  {first : Bool} {post : Cpu → Prop} {raw : RAM} {len depth cap count : Nat}
  {siblings : List Bytes}

def Clean (w : Registers) := ∀ i, ¬(0 < i ∧ i < 32) → w i < 2^64

def Held (w t : Registers) :=
  ∀ i, volatile i = false → i ≠ 1 → i ≠ 18 → i ≠ 19 → i ≠ 25 → t i = w i

theorem Held.refl (w : Registers) : Held w w := fun _ _ _ _ _ _ => rfl

theorem Held.put (h : Held w t) (i n : Nat)
    (ok : volatile i = true ∨ i = 1 ∨ i = 18 ∨ i = 19 ∨ i = 25) :
    Held w (RV64.put t i n) := by
  intro j quiet ra r18 r19 r25
  have ne : j ≠ i := by rintro rfl; simp [quiet,ra,r18,r19,r25] at ok
  exact (if_neg ne).trans (h j quiet ra r18 r19 r25)

theorem Held.clean (h : Held w t) (old : Clean w) : Clean t := by
  intro i far
  rw [h i (by simp [volatile]; omega) (by omega) (by omega) (by omega) (by omega)]
  exact old i far

theorem Held.restore (h : Held w t) (regs : Restores v w) : Held v t :=
  fun i quiet ne x y z => (h i quiet ne x y z).trans (regs i ne quiet)

def hashPC (start : Nat) (first : Bool) := if first then start+117 else start+166

def invoke (start : Nat) (first : Bool) (w : Registers) :=
  put (if first then firstPairRegs rv w else pairRegs rv w) 1 (address (hashPC start first))

theorem invoke.held (start : Nat) (first : Bool) (w : Registers) :
    Held w (invoke start first w) := by
  cases first <;> simp only [invoke,Bool.false_eq_true,↓reduceIte,firstPairRegs,pairRegs]
  all_goals
    repeat refine Held.put ?_ _ _ (by decide)
    exact Held.refl _

theorem Code.invokeCall (code : Code (loadLinked text 0) start byte operand word sha writer)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (pairPC start first) w m) :
    ∃ f, Link.AtPC text domain s f sha (invoke start first w) m := by
  cases first
  · have next := hit.then_tail image (by decide) (code.pair rv w)
    exact ⟨_,next.then_tail image (by decide) (Replay.direct_call code.hash _)⟩
  have next := hit.then_tail image (by decide) (code.firstPair rv w)
  exact ⟨_,next.then_tail image (by decide) (Replay.direct_call code.firstHash _)⟩

theorem invoke.args (space : Space domain sp) (ro : Constants domain m)
    (hit : Link.AtPC text domain s fuel sha (invoke start first w) m)
    (clean : Clean w) (ptr : w 2 = sp) (seed : first = false → w 18 = 0x1b9c4)
    (parts : Parts domain sp m xs ys) :
    Sha.Args domain (invoke start first w) (hashPC start first) m tag (order xs ys) true false ∧
    invoke start first w 18 = 0x1b9c4 ∧ invoke start first w 25 = (if first then sp+33 else w 25) ∧
    (first = true → invoke start first w 19 = 1) := by
  let t := invoke start first w
  have held := invoke.held start first w
  have fits : ∀ j, t j < 2^64 := by
    intro j
    by_cases h : 0 < j ∧ j < 32
    · exact hit.fits j h
    exact held.clean clean j h
  have stack : t 2 = sp := (held 2 rfl (by decide) (by decide) (by decide) (by decide)).trans ptr
  have input : t 10 = 0x1b9c4 := by
    cases first
    · change rv.plus (w 18) 0 = _
      rw [seed rfl]
      rfl
    rfl
  have table : t 12 = sp := by
    have eq : rv.plus (w 2) 0 = sp := by rw [ptr,space.addr (by decide),Nat.add_zero]
    cases first <;> exact eq
  have output : t 16 = sp+33 := by
    have eq : rv.plus (w 2) 33 = sp+33 := by rw [ptr,space.addr (by decide)]
    cases first <;> exact eq
  have := space.below
  have := space.fits
  change Sha.Args domain t _ _ _ _ _ _ ∧ t 18 = _ ∧ t 25 = _ ∧ (first = true → t 19 = 1)
  refine ⟨⟨fits,rfl,by omega,?_,ro.words,?_,?_,?_,?_,?_,?_,?_,by omega,?_,?_,?_,?_,
    by omega,by omega⟩,?_,?_,?_⟩
  · unfold Sha.base
    rw [stack]
    exact fun j lo hi => space.mapped j lo (by omega)
  · unfold Sha.base; omega
  · rw [input]; exact ro.state
  · rw [tag.size]; cases first <;> rfl
  · unfold Sha.Outside Sha.base; rw [tag.size]; omega
  · rw [table]
    intro j bs item
    obtain ⟨q,a,b,c,d,h⟩ := parts j bs item
    refine ⟨q,a,b,c,d,?_⟩
    unfold Sha.Outside Sha.base
    rw [stack]
    exact h.imp_right Or.inl
  · rw [order.size]; cases first <;> rfl
  · rw [table,order.size]; exact space.slot (k := 0) (by decide)
  · rw [order.size]; omega
  · cases first <;> rfl
  · cases first <;> rfl
  · rw [output]; exact space.slot (by decide)
  · cases first
    · exact seed rfl
    rfl
  · cases first
    · rfl
    exact output
  · rintro rfl; rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Tap
