import BatchCursorRequest

/-! Follow batch_visit through rs_cursor and retain the exact operand index and routine. -/
namespace RegScript.RV64.SailProof.Batch.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open BatchId

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {l : Site}
  {v w t u : Registers} {pc d c count fuel selector n table len id prev pos : Nat}
  {m a : RAM} {answer : Option Nat}

private theorem fits (state : Active domain v pc d w m)
    (hit : Link.AtPC text domain s fuel c w m)
    (bounds : ∀ i, v i < 2^64) : ∀ i, w i < 2^64 := by
  intro i
  by_cases physical : 0 < i ∧ i < 32
  · obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨x, eq, _⟩ := ready.gprs ⟨i-1, by omega⟩
    change x.toNat = w (i-1+1) at eq
    rw [Nat.sub_add_cancel physical.1] at eq
    rw [← eq]
    exact x.isLt
  rw [state.frame.fixed i (by simp [volatile]; omega) (by omega) (by simp [slots]; omega)]
  exact bounds i

private theorem resume
    (code : Cursor (loadLinked text 0) l c) (image : Link.Image text)
    (layout : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (state : Active domain v pc d t m) (exec : v 13 = 0)
    (index : t 22 = w 22) (routine : t 26 = w 26)
    (space : BankOp.Cursor.Space domain (base v) d (base v+44) (base v+32) pos)
    (result : BankOp.Cursor.Result text domain s t (l.start+60) (base v+44)
      (base v+32) pos id m answer) :
    Returned text domain s l v w pc d id pos m answer := by
  obtain ⟨a, ⟨_, u, saved, status, back⟩, bank, same, value⟩ := result
  have top := state.frame.top
  rw [state.sp] at top
  have := space.outputs
  have := space.apart
  have preserved : Active domain v pc d u a := by
    apply (state.move (u := u) (fun i quiet _ => saved i quiet)).store
    intro i range
    rw [same i (by unfold BankOp.Cursor.Outside BankOp.Cursor.base; rw [state.sp]; omega)]
    cases answer with
    | none => rfl
    | some => exact store_outside _ _ _ _ i (by omega)
  have test := code.status u
  refine ⟨a, fun i away => same i (by
    unfold BankOp.Cursor.Outside BankOp.Cursor.base; rw [state.sp]; omega), ?_⟩
  cases answer with
  | none =>
    rw [if_pos (show u 10 = 0 from status)] at test
    obtain ⟨t, held, failed, out⟩ :=
      preserved.reject image layout pop (back.then_tail image (by decide) test)
    exact ⟨t, _, held, failed, out⟩
  | some age =>
    rw [if_neg (show u 10 ≠ 0 by simp [status])] at test
    have mode := code.mode u
    rw [preserved.scan, if_neg (fun live => live exec)] at mode
    exact ⟨u, _, preserved, (saved 22 rfl).trans index, (saved 26 rfl).trans routine,
      bank, value age rfl, (back.then_tail image (by decide) test).then_tail image (by decide) mode⟩

theorem execute
    (code : Cursor (loadLinked text 0) l c) (linked : BankOp.Cursor.Code (loadLinked text 0) c)
    (image : Link.Image text) (layout : Layout (loadLinked text 0) l) (pop : Pop (loadLinked text 0) l)
    (hit : Link.AtPC text domain s fuel (l.start+54) w m)
    (state : Active domain v pc d w m) (stack : Mapped domain 176 (base v))
    (request : Request domain v m d selector table len id prev count)
    (exec : v 13 = 0) (sel : w 11 = rv.signed 32 selector) (arg : readLE m 4 (base v+64) = n) :
    Link.ThroughMemory text domain (fun back =>
      Returned text domain back l v w pc d id (BankOp.Cursor.position table selector) m
        (BankOp.Cursor.resolved selector prev n count)) s := by
  let t := put (bankArgs rv w d n) 1 (address (l.start+60))
  obtain ⟨active, bank, age, enter⟩ := code.call image hit state stack request.fields arg
  change Active domain v pc d t m at active
  change t 13 = base v+44 at bank
  change Link.AtPC text domain s (fuel+6) c t m at enter
  have top := state.frame.top
  rw [state.sp] at top
  have := state.frame.room
  have output : t 14 = base v+32 := by
    exact age.trans (by rw [(state.executing exec).age]; exact Nat.mod_eq_of_lt (by omega))
  have data : BankOp.Cursor.Input domain t (l.start+60) m selector n table len id prev count := by
    refine ⟨⟨fits active enter request.fits, rfl, ?_, ?_⟩, ?_, sel, rfl, request.valid,
      request.fields.small, arg ▸ read_fits m 4 _, request.fields.countVal, request.binding,
      request.bank, request.pointer, request.previous, request.live⟩
    · rw [active.sp]; exact request.room
    · unfold BankOp.Cursor.base; rw [active.sp]; exact request.scratch
    rw [active.sp, bank, output]
    exact request.space
  apply (linked.run image enter data).map
  intro back result
  rw [bank, output] at result
  exact code.resume image layout pop active exec rfl rfl request.space result

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch.Cursor
