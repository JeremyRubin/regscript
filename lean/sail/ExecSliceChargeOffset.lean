import ExecSliceChargeCode

/-! The indexed path reads the ordinal only when the activation
  byte permits it. Even the largest 22-bit start and 10-bit length
  give an exact address calculation for an 8-bit ordinal. -/
namespace RegScript.RV64.SailProof.SliceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseSliceFields CSource.Charge

namespace ChargeCode

variable {domain : Nat → Prop} {s : Cpu} {v w : Registers} {m : RAM}
  {text : List Nat} {pc slice fuel : Nat} {f : Fields} {work : Work} {ord : Option Nat}

private theorem badWidth (n : Nat) (bound : n < 1024) :
    519 < rv.addWord n (2^64-1) ↔ n = 0 ∨ 520 < n := by
  simp only [rv, addw, sx]
  split <;> omega

theorem check (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+142) w m) (active : Tracked domain v w pc m)
    (decoded : Decoded w f) (bound : f.width < 1024) :
    if f.width = 0 ∨ 520 < f.width then PolicyOp.Answer text domain s v pc m false
    else ∃ t, Tracked domain v t pc m ∧ Positioned t f f.start ∧ t 12%2 = f.indexed.toNat ∧
      Link.AtPC text domain s (fuel+2+3) (slice+147) t m := by
  have first := code.valid rv w
  rw [if_neg decoded.valid] at first
  let r := put w 10 (rv.plus 0 0)
  let t := checked rv r
  have next := hit.then_tail image (by decide) first
  have held : Tracked domain v t pc m :=
    ((active.put 10 _ (by decide)).put 14 _ (by decide)).put 15 _ (by decide)
  have test := code.width rv r
  have fields (op : Alu) : checked op r 14 = op.addWord (w 24) (2^64-1) ∧
      checked op r 15 = op.plus 0 519 := ⟨rfl, rfl⟩
  dsimp only at test
  rw [(fields rv).1, (fields rv).2, show rv.plus 0 519 = 519 from rfl, decoded.width] at test
  split
  · rename_i bad
    rw [if_pos ((badWidth _ bound).mpr bad)] at test
    exact held.toFrame.answer layout image (next.then_tail image (by decide) test) rfl
  rename_i valid
  rw [if_neg (mt (badWidth _ bound).mp valid)] at test
  exact ⟨t, held, ⟨decoded.width, decoded.length, decoded.start, decoded.selector,
    decoded.bytes, decoded.program⟩, decoded.indexed, next.then_tail image (by decide) test⟩

private theorem index_eq (pos : Positioned w f f.start) (start : f.start < 2^22)
    (length : f.length < 1024) {i : Nat} (small : i < 256) :
    shifted rv w i 22 = f.start + i*f.length := by
  have field (op : Alu) : shifted op w i 22 = op.plus (op.mul (w 20) i) (w 22) := rfl
  have bound := Nat.mul_le_mul (Nat.le_of_lt length) (Nat.le_of_lt small)
  rw [field, pos.length, pos.start,
    show rv.mul f.length i = f.length * i from Nat.mod_eq_of_lt (by omega),
    show rv.plus (f.length * i) f.start = f.length * i+f.start from Nat.mod_eq_of_lt (by omega),
    Nat.mul_comm, Nat.add_comm]

theorem position (code : ChargeCode (loadLinked text 0) slice)
    (layout : Layout (loadLinked text 0) slice) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (slice+182) w m) (active : Active domain v w pc m)
    (fields : Positioned w f f.start) (mode : w 12%2 = f.indexed.toNat)
    (machine : PolicyOp.VerifyMachine domain v m work)
    (ordinal : (if readLE m 1 (v 10+65) = 0 then none else some (readLE m 1 (v 10+64))) = ord)
    (start : f.start < 2^22) (length : f.length < 1024) :
    match f.offset ord with
    | none => PolicyOp.Answer text domain s v pc m false
    | some pos => ∃ n t, Active domain v t pc m ∧ Positioned t f pos ∧
        Link.AtPC text domain s n (slice+189) t m := by
  subst ord
  let t := put w 12 (rv.mask (w 12) 1)
  have held : Active domain v t pc m := active.put _ _ (by decide)
  have test := code.mode rv w
  have index : t 12 = f.indexed.toNat :=
    (Nat.and_two_pow_sub_one_eq_mod (w 12) 1).trans mode
  dsimp only at test
  rw [show put w 12 (rv.mask (w 12) 1) 12 = f.indexed.toNat from index] at test
  by_cases indexed : f.indexed = true
  · rw [indexed, if_neg (by decide)] at test
    have next := hit.then_tail image (by decide) test
    let flag := readLE m 1 (v 10+65)
    let i := readLE m 1 (v 10+64)
    let r := put t 10 flag
    have live : Active domain v r pc m := held.put _ _ (by decide)
    have := machine.room
    have branch : Link.AtPC text domain s (fuel+2+2)
        (if flag = 0 then slice+223 else slice+186) r m := by
      apply next.then_segment image (by decide)
      rw [code.active, show put w 12 (rv.mask (w 12) 1) 9 = v 10 from held.machine,
        show rv.plus (v 10) 65 = v 10+65 from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.load (fun k lo hi => machine.mapped k (by omega) (by omega))
        (show readLE m 1 (v 10+65) = flag from rfl) ?_
      dsimp only
      split <;> exact Link.Reaches.tail _ _ _ _
    by_cases missing : flag = 0
    · rw [if_pos missing] at branch ⊢
      simp only [Fields.offset, indexed, ↓reduceIte, bind, Option.bind_none]
      exact live.toFrame.answer layout image branch missing
    rw [if_neg missing] at branch ⊢
    simp only [Fields.offset, indexed, ↓reduceIte, bind, Option.bind_some, pure]
    have held' : Active domain v (shifted rv r i) pc m :=
      ((live.put 10 _ (by decide)).put 10 _ (by decide)).put 22 _ (by decide)
    have pos : Positioned r f f.start := ⟨fields.width, fields.length, fields.start,
      fields.selector, fields.bytes, fields.program⟩
    have small : i < 256 := read_fits m 1 _
    refine ⟨fuel+2+2+3, _, held', ⟨fields.width, fields.length, index_eq pos start length small,
      fields.selector, fields.bytes, fields.program⟩, ?_⟩
    apply branch.then_segment image (by decide)
    rw [code.offset, live.machine, show rv.plus (v 10) 64 = v 10+64 from Nat.mod_eq_of_lt (by omega)]
    exact Link.Reaches.load (fun k lo hi => machine.mapped k (by omega) (by omega))
      (show readLE m 1 (v 10+64) = i from rfl) (Link.Reaches.tail _ _ _ _)
  have no : f.indexed = false := Bool.eq_false_iff.mpr indexed
  rw [no, if_pos (by decide)] at test
  simp only [Fields.offset, indexed, pure]
  exact ⟨_, t, held, ⟨fields.width, fields.length, fields.start, fields.selector, fields.bytes,
    fields.program⟩, hit.then_tail image (by decide) test⟩

end ChargeCode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SliceOp
