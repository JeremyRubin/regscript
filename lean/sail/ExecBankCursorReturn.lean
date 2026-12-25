import ExecBankCursorWords
import ExecBankCursor

/-! After rs_cursor, recheck the selected bank and transfer the
  validated age to the shared READ or replacement dispatch. -/
namespace RegScript.RV64.SailProof.BankOp.Cursor

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w u t : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {start word cursor pc fuel p len id op pool selector n : Nat}
  {bs tail rest : Bytes}
variable {pos value : Nat} {answer : Option Nat}

def Returned (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc start id op pool pos : Nat) (m : RAM) (answer : Option Nat) :=
  ∃ a, (∀ i, i < BankOp.base v-64 ∨ BankOp.base v+40 ≤ i → a i = update m pos answer i) ∧
    match answer with
    | none => PolicyOp.Answer text domain s v pc a false
    | some value => ∃ w k, Aged domain v w pc a id op pool value ∧
        Link.AtPC text domain s k (if op = 0 then start+36 else start+329) w a

private theorem CallCode.success
    (code : CallCode (loadLinked text 0) start word cursor)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+256) w a)
    (saved : Pending domain v w pc a id op pool)
    (bank : readLE a 4 (BankOp.base v+32) = id) (small : id < 64)
    (read : readLE a 8 (BankOp.base v+8) = value) :
    ∃ t k, Aged domain v t pc a id op pool value ∧
      Link.AtPC text domain s k (if op = 0 then start+36 else start+329) t a := by
  have := saved.stack.top
  have := saved.stack.fits 2
  let t := complete rv w id
  have target : Link.AtPC text domain s (fuel+4) (start+260) t a := by
    apply hit.then_segment image (by decide)
    rw [code.matchBank, saved.sp,
      show rv.plus (BankOp.base v) 32 = BankOp.base v+32 from Nat.mod_eq_of_lt (by omega)]
    refine Link.Reaches.load (fun i lo hi => saved.stack.mapped i (by omega) (by omega)) bank ?_
    have eq : t 11 = t 9 := (show rv.signed 32 id = id from if_pos (by omega)).trans saved.bank.symm
    dsimp only
    rw [if_neg (show ¬t 11 ≠ t 9 from fun h => h eq)]
    exact Link.Reaches.tail _ _ _ _
  have aged : Aged domain v t pc a id op pool value := by
    refine ⟨?_, ?_, ?_, saved.bank, saved.index, saved.deques, read⟩
    · unfold t complete
      iterate 3 refine BankOp.Frame.put ?_ _ _ (by decide)
      exact saved.toFrame
    · change rv.plus (w 21) 0 = _
      rw [saved.machine]
      exact Nat.mod_eq_of_lt (saved.stack.fits 10)
    change rv.plus (w 20) 0 = _
    rw [saved.dst]
    exact Nat.mod_eq_of_lt (saved.stack.fits 13)
  exact ⟨t, _, aged, aged.branch code.branch image
    (target.then_tail image (by decide) (code.finish t))⟩

theorem CallCode.resume
    (code : CallCode (loadLinked text 0) start word cursor)
    (layout : BankOp.Layout (loadLinked text 0) start) (image : Link.Image text)
    (pending : Pending domain v u pc m id op pool) (small : id < 64)
    (above : v 2 ≤ pool) (apart : pos+4 ≤ BankOp.base v-64 ∨ pool+1847 ≤ pos)
    (result : Result text domain s u (start+255) (BankOp.base v+32)
      (BankOp.base v+8) pos id m answer) :
    Returned text domain s v pc start id op pool pos m answer := by
  obtain ⟨a, ⟨_, t, held, status, back⟩, bank, same, read⟩ := result
  have top := pending.stack.top
  have keep (i : Nat) (away : i < BankOp.base v-64 ∨ BankOp.base v+40 ≤ i) :
      a i = update m pos answer i :=
    same i (by unfold Outside base; rw [pending.sp]; omega)
  have frame : Pending domain v t pc a id op pool := by
    apply pending.keep held
    intro i lo hi
    rw [keep i (.inr lo)]
    cases answer with
    | none => rfl
    | some => exact store_outside _ _ _ _ _ (by omega)
  have test := code.status t
  refine ⟨a, keep, ?_⟩
  cases answer with
  | none =>
    rw [if_pos (show t 10 = 0 from status)] at test
    exact frame.toFrame.abort layout image (back.then_tail image (by decide) test)
  | some value =>
    rw [if_neg (show t 10 ≠ 0 by simp [status])] at test
    exact code.success image (back.then_tail image (by decide) test) frame bank small (read value rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp.Cursor
