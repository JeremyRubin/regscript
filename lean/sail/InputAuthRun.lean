import InputAuthGate

/-! Follow the verifier's indirect call to the external authentication
  address and provide the machine setup inputs for every allowed return. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {pc base start fuel callback user wire bytes : Nat} {ticks : UInt32}

theorem ThroughAuth.map {post other : Bool → Cpu → Prop}
    (run : ThroughAuth text domain s a w start callback user wire bytes post)
    (f : ∀ ok back, post ok back → other ok back) :
    ThroughAuth text domain s a w start callback user wire bytes other := by
  obtain ⟨n, u, reached, request, resume⟩ := run
  exact ⟨n, u, reached, request, fun ok back t ready ram same bit =>
    f ok back (resume ok back t ready ram same bit)⟩

def callbackRegs (w : Registers) (ticks : UInt32) (bytes user wire start : Nat) :=
  authRegs rv (checkedRegs w ticks bytes) user wire start

theorem Fixed.afterAuth (fixed : Fixed base caller w)
    (same : Restores (callbackRegs w ticks bytes user wire start) t) :
    Fixed base caller t := by
  refine ⟨(same 2 (by decide) rfl).trans fixed.sp, ?_⟩
  intro i quiet ne free
  have temp : i ≠ 1 ∧ i ≠ 8 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12 ∧
      i ≠ 13 ∧ i ≠ 15 ∧ i ≠ 16 := by
    simp [volatile] at quiet
    simp [slots] at free
    omega
  rw [same i temp.1 quiet]
  simp only [callbackRegs, authRegs, put, temp, ↓reduceIte]
  exact (fixed.checked ticks bytes).held i quiet ne free

theorem AuthInput.request (args : AuthInput domain base w m callback user wire bytes ticks)
    (hit : Link.AtPC text domain s fuel (start+115) w m) :
    AuthRequest w (callbackRegs w ticks bytes user wire start) start user wire bytes := by
  have pw : wire < 2^64 := args.program ▸ read_fits m 8 _
  exact ⟨rfl, rfl, Nat.mod_eq_of_lt pw, rfl,
    Nat.mod_eq_of_lt (authWord hit 5 (by decide)), rfl,
    Nat.mod_eq_of_lt (authWord hit 7 (by decide)), Nat.mod_eq_of_lt (authWord hit 6 (by decide))⟩

theorem AuthCode.enter (code : AuthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+115) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthInput domain base w m callback user wire bytes ticks)
    (outside : (loadLinked text 0).length ≤ callback)
    (cap : ticks.toNat ≤ 16000000) (fits : bytes ≤ 16 * w 29) :
    Link.AtPC text domain s (fuel+22) callback (callbackRegs w ticks bytes user wire start)
      (authRAM m base w) := by
  have first := code.checkTicks image hit stack fixed args
  rw [if_pos cap] at first
  have next := code.checkSize image first stack fixed args
  rw [if_pos fits] at next
  have := stack.top
  have := stack.room
  let u := checkedRegs w ticks bytes
  have reg : checkedRegs w ticks bytes 28 = address callback := args.target
  have src : rv.plus (u 11) 0 = w 11 := Nat.mod_eq_of_lt (authWord hit 11 (by decide))
  have addr (n : Nat) (small : n ≤ 432) : rv.plus (u 2) n = base+n := by
    change rv.plus (w 2) n = _
    rw [fixed.sp]
    exact Nat.mod_eq_of_lt (by omega)
  have target : address callback < 2^64 := args.target ▸ authWord hit 28 (by decide)
  apply next.then_segment image (k := 9) (by decide)
  have align : address callback % 4 = 0 := by unfold address origin; omega
  have external : ¬ (origin ≤ address callback ∧ address callback < address (loadLinked text 0).length) := by
    unfold address
    omega
  rw [code.call, src, addr 432 (by decide), addr 8 (by decide), addr 24 (by decide), reg,
    target_aligned target align]
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load args.verifier
    (((contextRAM.keep (w := w)).read 8 (w 11) args.apart).trans args.context) ?_
  refine Link.Reaches.load (fun k lo hi => stack.mapped k (by omega) (by omega))
    (((contextRAM.keep (w := w)).read 8 (base+432) (by omega)).trans args.program) ?_
  have len : checkedRegs w ticks bytes 12 = readLE m 8 (base+440) := args.length.symm
  refine Link.Reaches.store len ?_
  rw [dispatch, if_neg (fun ne => ne align), if_neg external]
  exact Link.Reaches.tail _ _ _ _

theorem AuthCode.run (code : AuthCode (loadLinked text 0) start)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+115) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (args : AuthInput domain base w m callback user wire bytes ticks)
    (outside : (loadLinked text 0).length ≤ callback)
    (cap : ticks.toNat ≤ 16000000) (fits : bytes ≤ 16 * w 29) :
    let a := authRAM m base w
    AuthWrites base a m ∧ AuthFields a base w wire bytes ticks ∧
      ThroughAuth text domain s a w start callback user wire bytes
        (fun ok back => ∃ t, AuthReturn domain base start caller a wire ok back t) := by
  have reached := code.enter image hit stack fixed args outside cap fits
  refine ⟨authRAM.keep, authRAM.fields args hit, _, _, reached, args.request hit, ?_⟩
  intro ok back t ready ram same bit
  exact ⟨t, ready, ram, fixed.afterAuth same, same 8 (by decide) rfl, bit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
