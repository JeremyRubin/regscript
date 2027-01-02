import ExecShaMix

/-! Run exactly 64 indexed rounds. Each step loads one SHA constant
  from the linked read-only section and one expanded message word. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}

structure Space (domain : Nat → Prop) (sp ctx : Nat) : Prop where
  stack : Mapped domain 432 sp
  below : 0x1cbb0 ≤ sp
  above : sp+432 ≤ ctx
  room : ctx+104 < 2^64
  state : Mapped domain 104 ctx

def Table (m : RAM) (sp : Nat) (ws : Array UInt32) (len : Nat) :=
  ∀ j, j < len → readLE m 4 (sp+72+4*j) = (read ws j).toNat

/-- Saved call arguments and loop cursors that compression must preserve. -/
def Static (i : Nat) :=
  i ∈ [0,2,3,4,8,9,18,19,22,23] ∨ 32 ≤ i

instance (i : Nat) : Decidable (Static i) := by unfold Static; infer_instance

def Kept (w t : Registers) := ∀ i, Static i → t i = w i

theorem Kept.refl (w : Registers) : Kept w w := fun _ _ => rfl

theorem Kept.put (h : Kept v w) (i x : Nat) (free : ¬ Static i) :
    Kept v (RV64.put w i x) := by
  intro j live
  exact (if_neg (show j ≠ i by rintro rfl; contradiction)).trans (h j live)

theorem Kept.trans (h : Kept v w) (g : Kept w t) : Kept v t :=
  fun j live => (g j live).trans (h j live)

def lastLanes (w : Registers) : Words :=
  ⟨word (w 5), word (w 29), word (w 17), word (w 1),
   word (w 14), word (w 28), word (w 27), word (w 26)⟩

private theorem round_last (w : Registers) (k x : Nat) :
    lastLanes (roundRegs rv w k x) = lanes (roundRegs rv w k x) := by
  have fields (op : Alu) :
      let u := roundRegs op w k x
      u 20 = op.plus (u 29) 0 ∧ u 16 = u 17 ∧ u 30 = op.plus (u 1) 0 ∧
      u 13 = op.plus (u 28) 0 ∧ u 12 = op.plus (u 27) 0 ∧ u 31 = op.plus (u 26) 0 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨b,c,d,f,g,h⟩ := fields rv
  rw [lanes, b, c, d, f, g, h]
  simp only [lastLanes, word.plus, word.zero, UInt32.add_zero]

private theorem round_kept (op : Alu) (w : Registers) (k x : Nat) :
    Kept w (roundRegs op w k x) := by
  unfold roundRegs
  iterate 52 refine Kept.put ?_ _ _ (by decide)
  exact Kept.refl _

private theorem round_fields (op : Alu) (w : Registers) (k x : Nat) :
    let u := roundRegs op w k x
    u 6 = op.plus (w 6) 4 ∧ u 7 = op.plus (w 7) 4 ∧ u 11 = w 11 ∧ u 21 = w 21 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem Code.rounds (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+110) w m) (frame : Space domain sp ctx)
    (constants : Constants domain m) (table : Table m sp ws 64) (bound : i < 64)
    (data : w 6 = sp+72+4 * i) (stop : w 23 = sp+328) (key : w 7 = 0x1ca70+4 * i)
    (words : lanes w = roundState initial ws i) :
    ∃ n t, Kept w t ∧ t 11 = w 11 ∧ t 21 = w 21 ∧
      lastLanes t = roundState initial ws 64 ∧ Link.AtPC text domain s n (start+163) t m := by
  suffices ∀ n, i+n = 64 → ∃ n t, Kept w t ∧ t 11 = w 11 ∧ t 21 = w 21 ∧
      lastLanes t = roundState initial ws 64 ∧ Link.AtPC text domain s n (start+163) t m from
    this (64 - i) (by omega)
  intro remaining eq
  induction remaining generalizing i w fuel with
  | zero => omega
  | succ remaining ih =>
    have := frame.above
    have := frame.room
    let k := Sha256Core.constants[i]!
    let x := read ws i
    let t := roundRegs rv w k.toNat x.toNat
    have saved : Kept w t := round_kept _ _ _ _
    have addr : rv.plus (w 6) 4 = sp+72+4*(i+1) := by
      rw [data]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have next : Link.AtPC text domain s (fuel+53)
        (if i+1 < 64 then start+110 else start+163) t m := by
      apply hit.then_segment image (by decide)
      rw [code.round, addr, stop, data, key,
        show rv.plus (0x1ca70+4 * i) 0 = 0x1ca70+4 * i from Nat.mod_eq_of_lt (by omega),
        show rv.plus (sp+72+4 * i) 0 = sp+72+4 * i from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun j lo hi => constants.words j (by omega) (by omega))
        (constants.table i bound) ?_
      refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega))
        (table i bound) ?_
      dsimp only
      by_cases more : i+1 < 64
      · rw [if_pos (show sp+72+4*(i+1) ≠ sp+328 by omega), if_pos more]
        exact Link.Reaches.tail _ _ _ _
      rw [if_neg (show ¬ (sp+72+4*(i+1) ≠ sp+328) by omega), if_neg more]
      exact Link.Reaches.tail _ _ _ _
    obtain ⟨ptr, kptr, b, a⟩ := round_fields rv w k.toNat x.toNat
    have newState : lanes t = roundState initial ws (i+1) := by
      rw [roundState_succ, ← words]
      exact round_eq _ _ _
    by_cases more : i+1 < 64
    · rw [if_pos more] at next
      have key' : t 7 = 0x1ca70+4*(i+1) := by
        unfold t
        rw [kptr, key]
        exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
      obtain ⟨n, u, kept, b', a', result, exit⟩ :=
        ih next more (ptr.trans addr)
          ((saved 23 (by decide)).trans stop) key' newState (by omega)
      exact ⟨n, u, saved.trans kept, b'.trans b, a'.trans a, result, exit⟩
    rw [if_neg more] at next
    rw [show i+1 = 64 by omega] at newState
    exact ⟨_, t, saved, b, a, (round_last _ _ _).trans newState, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
