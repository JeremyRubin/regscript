import InputWitnessCount

/-! Reload both decoded program words and the control span after sizing.
  Save the decoded pointer and length just below the caller's spills. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w t caller : Registers} {base start pc fuel wire bytes len ptr n : Nat}

def spanRAM (m : RAM) (base wire bytes : Nat) :=
  storeLE (storeLE m 8 (base+424) wire) 8 (base+432) bytes

theorem spanRAM.same {k : Nat} (away : k < base+424 ∨ base+440 ≤ k) :
    spanRAM m base wire bytes k = m k := by
  unfold spanRAM
  iterate 2 rw [store_outside _ _ _ _ _ (by omega)]

theorem spanRAM.keep : FrameWrites base (spanRAM m base wire bytes) m :=
  fun _ away => spanRAM.same (by omega)

theorem spanRAM.words (program : WitnessItem domain m (w 12+16) wire bytes) (base : Nat) :
    readLE (spanRAM m base wire bytes) 8 (base+424) = wire ∧
    readLE (spanRAM m base wire bytes) 8 (base+432) = bytes := by
  have ptr : wire < 256^8 := program.data ▸ read_fits m 8 _
  have len : bytes < 256^8 := program.length ▸ read_fits m 8 _
  exact ⟨(read_same 8 (base+424) fun k lo hi =>
    store_outside _ _ _ _ k (by omega)).trans (read_store _ _ _ _ ptr), read_store _ _ _ _ len⟩

theorem Fixed.spans (fixed : Fixed base caller w) (op : Alu) (wire bytes ptr n : Nat) :
    Fixed base caller (spans op w wire bytes ptr n) := by
  unfold Input.spans
  iterate 5 refine Fixed.write ?_ _ _ (by decide)
  exact fixed

theorem SelectCode.fetch (code : SelectCode (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+93) w m)
    (stack : Stack domain base caller pc m) (fixed : Fixed base caller w)
    (program : WitnessItem domain m (w 12+16) wire bytes)
    (control : WitnessItem domain m (w 12+32) ptr n) :
    Link.AtPC text domain s (fuel+8) (if w 13 ≠ 4 then start+108 else start+101)
      (spans rv w wire bytes ptr n) (spanRAM m base wire bytes) := by
  have := stack.top
  have := stack.room
  have := control.room
  have slot (i : Nat) (hi : i ≤ 40) : rv.plus (w 12) i = w 12 + i :=
    Nat.mod_eq_of_lt (by omega)
  have saved (i : Nat) (hi : i ≤ 432) : rv.plus base i = base + i :=
    Nat.mod_eq_of_lt (by omega)
  apply hit.then_segment image (k := 8) (by decide)
  rw [code.load, slot 16 (by decide), slot 24 (by decide), slot 32 (by decide),
    slot 40 (by decide), fixed.sp, saved 424 (by decide), saved 432 (by decide)]
  refine Link.Reaches.load (fun k lo hi => program.mapped k lo (by omega)) program.data ?_
  refine Link.Reaches.load (fun k lo hi => program.mapped k (by omega) hi) program.length ?_
  refine Link.Reaches.load (fun k lo hi => control.mapped k lo (by omega)) control.data ?_
  refine Link.Reaches.load (fun k lo hi => control.mapped k (by omega) hi) control.length ?_
  dsimp only
  rw [show spans rv w wire bytes ptr n 7 = 4 from rfl]
  refine Link.Reaches.store rfl (Link.Reaches.store rfl ?_)
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
