import ExecPolicyScriptDecodeGuards

/-! Replay the reader through its return for an arbitrary input span,
  including the empty and oversized cases. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptDecode

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open VM.CPolicyWord

variable {domain : Nat → Prop} {s : Cpu} {v w t : Registers} {m : RAM} {text : List Nat}
  {site pc fuel p dst i j acc : Nat} {neg : Bool} {x : UInt64} {b top : UInt8} {xs : Bytes}

private theorem Code.short (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (site+4) w m)
    (caller : Caller v pc) (room : dst+8 < 2^64) (args : Args v w p xs.length dst)
    (span : SourceOp.Borrow domain m p xs) (bound : xs.length ≤ 9) :
    Result text domain s v m pc dst (decodeBits xs) := by
  have step := code.empty rv w
  rw [args.size,show rv.plus xs.length 0 = xs.length from Nat.mod_eq_of_lt (by omega)] at step
  have kept := args.regs.trans (.put_reg w 13 xs.length rfl)
  by_cases empty : xs.length = 0
  · rw [if_pos empty] at step
    have hit' := hit.then_tail image (by decide) step
    have zero := hit'.then_tail image (by decide) (code.zero rv _)
    have decoded : decodeBits xs = answer false 0 := by
      rw [List.length_eq_zero_iff.mp empty]; rfl
    rw [decoded]
    exact code.finish image zero caller (kept.trans (.put_reg _ _ _ rfl))
      args.output room empty rfl
  rw [if_neg empty] at step
  have next := hit.then_tail image (by decide) step
  obtain ⟨ys,top,rfl⟩ : ∃ ys top, xs = ys ++ [top] := by
    cases rev : xs.reverse with
    | nil =>
      have := congrArg List.length rev
      simp only [List.length_reverse,List.length_nil] at this
      contradiction
    | cons top ys =>
      exact ⟨ys.reverse,top,by rw [←List.reverse_cons,←rev,List.reverse_reverse]⟩
  rw [List.length_append,List.length_singleton] at bound
  exact code.nonempty (xs := ys) (top := top) image next caller room
    ⟨kept,args.ptr,args.size.trans (by simp),args.output⟩ (by change (ys ++ [top]).length = _; simp)
    span (by omega)

theorem Code.run (code : Code (loadLinked text 0) site) (image : Link.Image text) :
    Unpack.Decode text site := by
  intro domain s fuel w m pc p xs dst hit link ptr len out span room _
  have caller : Caller w pc := by
    refine ⟨link,?_⟩
    obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs 0
    change word.toNat = w 1 at eq
    rw [← link, ← eq]
    exact word.isLt
  let u := put w 13 9
  have step : runSegment (loadLinked text 0) rv 2 site w =
      if 9 ≥ w 11 then .tail (address (site+4)) u else .tail (address (site+2)) u :=
    code.length rv w
  rw [len] at step
  change Result text domain s w m pc dst (decodeBits xs)
  by_cases short : xs.length ≤ 9
  · rw [if_pos short] at step
    exact code.short image (hit.then_tail image (by decide) step) caller room
      ⟨.put_reg w 13 9 rfl,ptr,len,out⟩ span short
  rw [if_neg short] at step
  rw [decodeBits,if_neg short]
  exact code.long.run image (hit.then_tail image (by decide) step) caller (.put_reg _ _ _ rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptDecode
