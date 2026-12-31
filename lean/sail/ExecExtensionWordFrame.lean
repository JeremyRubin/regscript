import ExecExtensionWordInput

namespace RegScript.RV64.SailProof.ExtensionOp.Word

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

theorem Input.outputFits (h : Input domain v pc p len m sel bs) : v 12 < 2^64 := by
  have := h.data.room
  have := h.below
  omega

theorem Input.spFits (h : Input domain v pc p len m sel bs) : v 2 < 2^64 :=
  Nat.lt_of_le_of_lt h.above h.outputFits

def saved (v : Registers) (m : RAM) := applyStores (Spill.saves v (base v) slots) m

theorem slots.inside : ∀ x ∈ slots, 24 ≤ x.2 ∧ x.2+8 ≤ 48 := by decide

theorem Input.top (h : Input domain v pc p len m sel bs) : base v+48 = v 2 :=
  Nat.sub_add_cancel h.room

theorem saved.keep {i : Nat} (room : 48 ≤ v 2) (away : i < base v+24 ∨ v 2 ≤ i) :
    saved v m i = m i := by
  apply Spill.untouched_byte
  intro x mem
  have := slots.inside x mem
  unfold base at *
  omega

structure Live (v w : Registers) (a : RAM) : Prop where
  sp : w 2 = base v
  out : w 8 = v 12
  fixed : ∀ i, volatile i = false → i ≠ 2 → i ∉ slots.map Prod.fst → w i = v i
  stored : ∀ x ∈ slots, readLE a 8 (base v+x.2) = v x.1

theorem Live.keep (live : Live v w a) (held : Preserved w t)
    (same : ∀ k, base v+24 ≤ k → k < base v+48 → z k = a k) : Live v t z := by
  refine ⟨(held 2 rfl).trans live.sp, (held 8 rfl).trans live.out,
    fun i quiet sp out => (held i quiet).trans (live.fixed i quiet sp out), ?_⟩
  intro x mem
  have := slots.inside x mem
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (live.stored x mem)

theorem Live.after (live : Live v w a) (held : Preserved w t) : Live v t a :=
  live.keep held (fun _ _ _ => rfl)

theorem Live.finish (live : Live v w a) (code : Code (loadLinked text 0) start byte source)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+65) w a)
    (h : Input domain v pc p len m sel bs) :
    ∃ t, Preserved v t ∧ t 10 = w 10 ∧ Link.AtPC text domain s (fuel+5) pc t a := by
  refine code.pop.run image hit (by rw [live.sp, h.top]) h.spFits h.link
    (by decide) (by decide) (by decide) live.fixed ?_
  intro x mem
  have := slots.inside x mem
  rw [live.sp]
  exact ⟨this.2, fun k lo hi => h.stack k (by omega) (by omega), live.stored x mem⟩

structure State (v w : Registers) (p len : Nat) (m a : RAM) (bs : Bytes) : Prop extends Live v w a where
  current : OperandReader (v 11) p len a bs
  scratch : Scratch v a m

theorem State.failure (state : State v w p len m a bs)
    (code : Code (loadLinked text 0) start byte source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+65) w a)
    (h : Input domain v pc p len m sel bs) (failure : w 10 = 0) :
    Result text domain s v pc p len m bs none := by
  obtain ⟨t,held,out,done⟩ := state.finish code image hit h
  exact ⟨_, t, a, held, out.trans failure, done, state.current, by simp,
    fun k lo hi _ => state.scratch k lo hi⟩

theorem State.success (state : State v w p len m a bs)
    (code : Code (loadLinked text 0) start byte source) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+61) w a)
    (h : Input domain v pc p len m sel bs) (x : UInt64) (result : w 10 = x.toNat) :
    Result text domain s v pc p len m bs (some x) := by
  let z := storeLE a 8 (v 12) x.toNat
  have := h.top
  have := h.above
  have := h.below
  have := h.separate
  have next : Link.AtPC text domain s (fuel+3) (start+65) (put w 10 1) z := by
    apply hit.then_segment image (by decide)
    rw [code.store,state.out,show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt h.outputFits]
    exact Link.Reaches.store result (Link.Reaches.tail _ _ _ _)
  have live : Live v (put w 10 1) z := state.toLive.keep (.put_reg _ _ _ rfl)
    (fun k lo hi => store_outside _ _ _ _ _ (by omega))
  obtain ⟨t,held,out,done⟩ := live.finish code image next h
  refine ⟨_, t, z, held, out, done, state.current.keep ?_, ?_, ?_⟩
  · exact fun k inside => store_outside _ _ _ _ _ (by omega)
  · intro y eq
    cases eq
    exact read_store _ _ _ _ x.toNat_lt
  intro k lo hi away
  exact (store_outside _ _ _ _ _ (away.resolve_left (by simp))).trans (state.scratch k lo hi)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Word
