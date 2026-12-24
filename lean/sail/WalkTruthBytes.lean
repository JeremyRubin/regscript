import WalkTruthCode

/-! Follow the byte loop for a nonempty source span. Each iteration
  advances the pointer and ORs a single nonzero test into the
  accumulator, even after an earlier byte was nonzero. -/
namespace RegScript.RV64.SailProof.WalkBatch.Conditional

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v u w t r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc start source byte compact fuel p len n pos mid stop : Nat}
  {sel b : UInt8} {bs : List UInt8} {acc : Bool}

structure Retains (v w : Registers) : Prop where
  saved : Preserved v w
  reader : w 11 = v 11
  slot : w 12 = v 12

theorem Retains.trans (first : Retains v w) (next : Retains w t) : Retains v t :=
  ⟨first.saved.trans next.saved, next.reader.trans first.reader, next.slot.trans first.slot⟩

theorem Retains.put (held : Retains v w) (i x : Nat)
    (ok : volatile i = true ∧ 11 ≠ i ∧ 12 ≠ i) :
    Retains v (RV64.put w i x) :=
  ⟨held.saved.trans (.put_reg _ _ _ ok.1), by rw [RV64.put, if_neg ok.2.1, held.reader],
    by rw [RV64.put, if_neg ok.2.2, held.slot]⟩

theorem Retains.refl (v : Registers) : Retains v v := ⟨.refl _, rfl, rfl⟩

def bit (b : Bool) : Nat := if b then 1 else 0

private theorem update (acc : Bool) (b : UInt8) :
    rv.join (bit acc) (rv.ltU 0 b.toNat) = bit (acc || (b != 0)) := by
  cases acc <;> by_cases zero : b = 0
  all_goals try subst b; rfl
  all_goals
    have pos : 0 < b.toNat := Nat.pos_of_ne_zero (fun eq => zero (UInt8.toNat_inj.mp eq))
    simp [bit, rv, sltu, pos, zero]

private theorem tail (value : SourceOp.Borrow domain m p (b::bs)) :
    SourceOp.Borrow domain m (p+1) bs := by
  have := value.room
  simp only [List.length_cons] at this
  refine ⟨by omega, ?_, ?_⟩
  · exact fun i lo hi => value.mapped i (by omega) (by rw [List.length_cons]; omega)
  intro i x found
  rw [Nat.add_assoc, Nat.add_comm 1 i]
  exact value.bytes (i+1) x found

theorem TruthCode.bytes (code : TruthCode (loadLinked text 0) start source)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+647) w m)
    (value : SourceOp.Borrow domain m p (b::bs)) (cursor : w 14 = p)
    (limit : w 13 = p+(b::bs).length) (state : w 10 = bit acc) :
    ∃ n t, Retains w t ∧ t 10 = bit (acc || (b::bs).any (· != 0)) ∧
      Link.AtPC text domain s n (start+652) t m := by
  induction bs generalizing w p fuel b acc with
  | _ =>
    have room := value.room
    rw [List.length_cons] at room limit
    let r := testRegs rv w b.toNat
    have held : Retains w r := by
      unfold r testRegs
      iterate 4 refine Retains.put ?_ _ _ (by decide)
      exact .refl _
    have next : r 14 = p+1 := by
      change rv.plus (w 14) 1 = _
      rw [cursor]; exact Nat.mod_eq_of_lt (by omega)
    have newAcc : r 10 = bit (acc || (b != 0)) := by
      have val (op : Alu) : testRegs op w b.toNat 10 = op.join (w 10) (op.ltU 0 b.toNat) := rfl
      unfold r
      rw [val, state, update]
    have step : Link.AtPC text domain s (fuel+5)
        (if r 14 ≠ w 13 then start+647 else start+652) r m := by
      apply hit.then_segment image (by decide)
      rw [code.byte, cursor, show rv.plus p 0 = p from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi =>
        value.mapped k lo (by rw [List.length_cons]; omega)) (value.bytes 0 b rfl) ?_
      dsimp only
      split <;> exact Link.Reaches.tail _ _ _ _
    rw [next, limit] at step
    rw [List.any_cons, ← Bool.or_assoc]
    first
    | rw [if_neg (by simp)] at step
      exact ⟨_, r, held, by simpa using newAcc, step⟩
    | rename_i c cs ih
      rw [if_pos (by simp)] at step
      have endPos : r 13 = p+1+(c::cs).length := by
        change w 13 = _
        rw [limit]; omega
      obtain ⟨n, t, same, result, back⟩ := ih step (tail value) next endPos newAcc
      exact ⟨n, t, held.trans same, result, back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Conditional
