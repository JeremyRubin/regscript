import ExecBankPushDebit

/-! The last four argument writes select overwrite exactly for WRITE. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch CSource.Charge

variable {text : List Nat} {domain : Nat → Prop} {m a : RAM} {s back : Cpu}
  {v w t u : Registers} {start pc fuel pool id op workspace width reg len p push : Nat}
  {work : Work} {ok : Bool}

theorem PushCode.invoke (code : PushCode (loadLinked text 0) start push)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+310) w m)
    (frame : Frame domain v w pc m) (deques : w 8 = pool) (bank : w 9 = id)
    (ptr : w 12 = p) (size : w 15 = len) (kind : w 19 = rv.plus op (2^64-1))
    (mode : op = 1 ∨ op = 2) (room : pool+1592 ≤ 2^64) (small : id < 64) (fit : len ≤ 520) :
    ∃ u, PushCall text domain s v u pc start push m pool id op p len := by
  have replace : rv.ltU (w 19) 1 = (decide (op = 1)).toNat := by
    rw [kind]
    rcases mode with rfl | rfl <;> rfl
  have route := code.arguments rv w
  rw [deques, bank, size, replace, show rv.plus pool 0 = pool from Nat.mod_eq_of_lt (by omega),
    show rv.plus id 0 = id from Nat.mod_eq_of_lt (by omega),
    show rv.plus len 0 = len from Nat.mod_eq_of_lt (by omega)] at route
  have startCall := hit.then_tail image (by decide) route
  have call := startCall.then_tail image (by decide) (Replay.direct_call code.call _)
  refine ⟨_, ?_, ?_, _, call⟩
  · iterate 5 refine Frame.put ?_ _ _ (by decide)
    exact frame
  exact ⟨rfl, rfl, rfl, ptr, rfl, rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
