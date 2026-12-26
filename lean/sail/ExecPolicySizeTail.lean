import ExecPolicySizeCode

/-! The program-length shortcut advances the cursor directly and
  tail-calls the writer after restoring all six policy spills. -/
namespace RegScript.RV64.SailProof.PolicyOp.Size

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v w t : Registers} {s : Cpu} {m : RAM}
  {text : List Nat} {pc policy fuel operand word p len n : Nat}
  {work : Work} {sel : UInt8} {bs : List UInt8}

private theorem reload {entries : List (Nat × Nat)} {endAt : Link.Exit}
    {next : Registers → Trace} (frame : Frame domain v w pc m) (sub : entries ⊆ slots)
    (done : Link.Reaches domain (next (Spill.reset v entries t)) m endAt) :
    Link.Reaches domain (Spill.restore rv (base v) next entries t) m endAt := by
  induction entries generalizing t with
  | nil => exact done
  | cons x xs ih =>
    have mem := sub List.mem_cons_self
    have := slots.inside x mem
    have := frame.stack.top
    have := frame.stack.fits 2
    rw [Spill.restore, show rv.plus (base v) x.2 = base v+x.2 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => frame.stack.mapped i (by omega) (by omega))
      (frame.stored x mem) ?_
    exact ih (fun _ h => sub (List.mem_cons_of_mem _ h)) done

theorem AtWord.fits (hit : Link.AtPC text domain s fuel word t m)
    (fits : ∀ i, v i < 2^64)
    (outside : ∀ i, ¬(0 < i ∧ i < 32) → t i = v i) : ∀ i, t i < 2^64 := by
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change word.toNat = t (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact word.isLt
  rw [outside i physical]
  exact fits i

theorem Code.forward (code : Code (loadLinked text 0) policy operand word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+317) w m)
    (active : Active domain v w pc m) (size : w 12 = n) :
    AtWord text domain s v pc word m n := by
  let a := put (put w 10 (v 10)) 11 (v 13)
  let restored := Spill.reset v slots a
  have sp : restored 2 = base v := active.sp
  have pop : Link.AtPC text domain s (fuel+9) (policy+326) (put restored 2 (v 2)) m := by
    apply hit.then_segment image (by decide)
    rw [code.restore, Unary.arguments, active.machine, active.dest, active.sp,
      show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (active.stack.fits 10),
      show rv.plus (v 13) 0 = v 13 from Nat.mod_eq_of_lt (active.stack.fits 13)]
    apply reload active.toFrame (List.Subset.refl _)
    have top : restored 2+624 = v 2 := by rw [sp, active.stack.top]
    have add : rv.plus (restored 2) 624 = v 2 :=
      (Nat.mod_eq_of_lt (by have := active.stack.fits 2; omega)).trans top
    change Link.Reaches _ (.tail _ (put restored 2 (rv.plus (restored 2) 624))) _ _
    rw [add]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨upper, step⟩ := Link.tailJump code.jump
  let t := put (put restored 2 (v 2)) 6 upper
  have held : Preserved v t := by
    intro i quiet
    have ne : i ≠ 6 := by rintro rfl; contradiction
    unfold t
    rw [put, if_neg ne]
    by_cases eq : i = 2
    · subst i; rfl
    rw [put, if_neg eq]
    apply Spill.reset_eq
    by_cases mem : i ∈ slots.map Prod.fst
    · exact .inr mem
    exact .inl (((active.put 10 (v 10) (by decide)).put 11 (v 13) (by decide)).fixed i quiet eq mem)
  have out := pop.then_tail image (by decide) (step _)
  refine ⟨pc, _, t, out, AtWord.fits out active.stack.fits ?_, active.stack.link, rfl, rfl,
    size, Nat.sub_le _ _, Nat.le_refl _, ?_⟩
  · exact fun i away => held i (by simp [volatile]; omega)
  rintro r ok back ⟨f, u, kept, value, returned⟩ _
  exact ⟨f, u, held.trans kept, value, returned⟩

theorem Code.programSize (code : Code (loadLinked text 0) policy operand word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+314) w m)
    (frame : Active domain v w pc m) (data : VerifyMachine domain v m work)
    (above : v 2 ≤ v 11) (below : v 11+24 ≤ v 10)
    (input : OperandReader (v 11) p len m (sel::bs)) (pos : w 10 = len-(sel::bs).length)
    (size : readLE m 8 (v 10+80) = n) :
    AtWord text domain s v pc word (OperandReader.advance (v 11) len (sel::bs) 1 m) n := by
  have := data.room
  have := input.fits
  have := input.remaining
  rw [List.length_cons] at this
  let t := put (put w 10 (len-(sel::bs).length+1)) 12 n
  have next : Link.AtPC text domain s (fuel+3) (policy+317) t
      (OperandReader.advance (v 11) len (sel::bs) 1 m) := by
    apply hit.then_segment image (by decide)
    rw [code.program, frame.machine, frame.reader, pos,
      show rv.plus (v 11) 16 = v 11+16 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (v 10) 80 = v 10+80 from Nat.mod_eq_of_lt (by omega),
      show rv.plus (len-(sel::bs).length) 1 = len-(sel::bs).length+1 from
        Nat.mod_eq_of_lt (by rw [List.length_cons]; omega)]
    refine Link.Reaches.store rfl ?_
    exact Link.Reaches.load (fun i lo hi => data.mapped i (by omega) (by omega))
      ((read_disjoint _ _ _ _ _ _ (by omega)).trans size) (Link.Reaches.tail _ _ _ _)
  exact code.forward image next (frame.keep
    ((Preserved.put_reg _ _ _ rfl).trans (.put_reg _ _ _ rfl))
    (fun i lo hi => store_outside _ _ _ _ _ (by omega))) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Size
