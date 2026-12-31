import ExecShaRounds

/-! Extend the table in place. The carried word is the word from 16 rounds back. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Update

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t : Registers}
  {m a z : RAM} {s : Cpu} {start fuel sp ctx i : Nat}
  {ws : Array UInt32} {initial : Words} {input : Vector UInt32 16}

def Beyond (sp : Nat) (a m : RAM) :=
  ∀ k, k < sp+72 ∨ sp+328 ≤ k → a k = m k

theorem Beyond.trans (h : Beyond sp z a) (g : Beyond sp a m) :
    Beyond sp z m := fun k b => (h k b).trans (g k b)

theorem Table.store (table : Table m sp ws i) (top : i < 64) :
    let a := storeLE m 4 (sp+72+4 * i) (read ws i).toNat
    Table a sp ws (i+1) ∧ Beyond sp a m := by
  refine ⟨?_,fun k b => store_outside _ _ _ _ _ (by omega)⟩
  intro j h
  by_cases eq : j = i
  · subst j
    exact read_store _ _ _ _ (UInt32.toNat_lt _)
  exact (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans (table _ (by omega))

def Expands (ws : Array UInt32) :=
  ∀ i, 16 ≤ i → i < 64 →
    read ws i = nextWord (read ws (i-16)) (read ws (i-7))
      (read ws (i-15)) (read ws (i-2))

private theorem expand_kept (op : Alu) (w : Registers) (x y z : Nat) :
    Kept w (expandRegs op w x y z) := by
  unfold expandRegs
  iterate 26 refine Kept.put ?_ _ _ (by decide)
  exact Kept.refl _

theorem Code.expandAll (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+63) w m) (frame : Space domain sp ctx)
    (correct : Expands ws) (low : 16 ≤ i) (top : i < 64) (table : Table m sp ws i)
    (data : w 11 = sp+72+4 * i) (stop : w 23 = sp+328)
    (prev : Sha.word (w 12) = read ws (i-16)) :
    ∃ n t a, Kept w t ∧ Table a sp ws 64 ∧ Beyond sp a m ∧
      Link.AtPC text domain s n (start+91) t a := by
  suffices ∀ n, i+n = 64 → ∃ n t a, Kept w t ∧ Table a sp ws 64 ∧ Beyond sp a m ∧
      Link.AtPC text domain s n (start+91) t a from this (64 - i) (by omega)
  intro remaining eq
  induction remaining generalizing i w m fuel with
  | zero => omega
  | succ remaining ih =>
    have := frame.above
    have := frame.room
    let x := read ws (i-7)
    let y := read ws (i-2)
    let z := read ws (i-15)
    let t := expandRegs rv w x.toNat y.toNat z.toNat
    let a := storeLE m 4 (sp+72+4 * i) (read ws i).toNat
    have saved : Kept w t := expand_kept _ _ _ _ _
    have addr : rv.plus (w 11) 4 = sp+72+4*(i+1) := by
      rw [data]
      exact (Nat.mod_eq_of_lt (by omega)).trans (by omega)
    have next : Link.AtPC text domain s (fuel+28)
        (if i+1 < 64 then start+63 else start+91) t a := by
      apply hit.then_segment image (by decide)
      rw [code.expand, addr, stop, data,
        show rv.plus (sp+72+4 * i) (2^64-28) = sp+72+4*(i-7) by simp only [rv,add]; omega,
        show rv.plus (sp+72+4 * i) (2^64-8) = sp+72+4*(i-2) by simp only [rv,add]; omega,
        show rv.plus (sp+72+4 * i) (2^64-60) = sp+72+4*(i-15) by simp only [rv,add]; omega,
        show rv.plus (sp+72+4 * i) 0 = sp+72+4 * i from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega))
        (table (i-7) (by omega)) ?_
      refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega))
        (table (i-2) (by omega)) ?_
      refine Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega))
        (table (i-15) (by omega)) ?_
      dsimp only
      rw [expandWord_eq, prev, ← correct _ low top]
      refine Link.Reaches.store rfl ?_
      by_cases more : i+1 < 64
      · rw [if_pos (show sp+72+4*(i+1) ≠ sp+328 by omega), if_pos more]
        exact Link.Reaches.tail _ _ _ _
      rw [if_neg (show ¬ (sp+72+4*(i+1) ≠ sp+328) by omega), if_neg more]
      exact Link.Reaches.tail _ _ _ _
    obtain ⟨tab, same⟩ := table.store top
    by_cases more : i+1 < 64
    · rw [if_pos more] at next
      have back : Sha.word (t 12) = read ws (i+1-16) := by
        rw [show t 12 = rv.plus z.toNat 0 from rfl, word.plus, word.ofWord,
          word.zero, UInt32.add_zero, show i+1-16 = i-15 by omega]
      obtain ⟨n, u, b, kept, tab', same', exit⟩ :=
        ih next (by omega) more tab addr ((saved 23 (by decide)).trans stop) back (by omega)
      exact ⟨n, u, b, saved.trans kept, tab', same'.trans same, exit⟩
    rw [if_neg more] at next
    rw [show i+1 = 64 by omega] at tab
    exact ⟨_, t, a, saved, tab, same, next⟩

theorem Code.expandTable (code : Code (loadLinked text 0) start) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+61) w m) (frame : Space domain sp ctx)
    (correct : Expands ws) (table : Table m sp ws 16)
    (stack : w 2 = sp) (data : w 22 = sp+136) (stop : w 23 = sp+328) :
    ∃ n t a, Kept w t ∧ Table a sp ws 64 ∧ Beyond sp a m ∧
      Link.AtPC text domain s n (start+91) t a := by
  have := frame.above
  have := frame.room
  let t := scheduleRegs rv w (read ws 0).toNat
  have saved : Kept w t := by
    unfold t scheduleRegs
    iterate 2 refine Kept.put ?_ _ _ (by decide)
    exact Kept.refl _
  have next : Link.AtPC text domain s (fuel+2) (start+63) t m := by
    apply hit.then_segment image (by decide)
    rw [code.schedule, stack, show rv.plus sp 72 = sp+72 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun j lo hi => frame.stack j (by omega) (by omega))
      (table 0 (by decide)) (.tail _ _ _ _)
  have ptr : t 11 = sp+72+4*16 := by
    rw [show t 11 = rv.plus (w 22) 0 from rfl, data]
    exact Nat.mod_eq_of_lt (by omega)
  have word0 : Sha.word (t 12) = read ws (16-16) :=
    (word.signed _).trans (word.ofWord _)
  obtain ⟨n, u, b, kept, tab, same, exit⟩ := code.expandAll image next frame correct
    (Nat.le_refl 16) (by decide) table ptr stop word0
  exact ⟨n, u, b, saved.trans kept, tab, same, exit⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Update
