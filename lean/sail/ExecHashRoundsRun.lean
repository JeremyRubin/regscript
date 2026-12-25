import ExecHashRoundsInput

/-! Induct over the remaining iterations, without unrolling any particular
  counter interval. A failed digest returns before the copy and branch. -/
namespace RegScript.RV64.SailProof.HashOp.Rounds

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc helper fuel i table : Nat} {parts : List Bytes}
  {value seed reply : Bytes} {svc : Link.Services}

def Result (text : List Nat) (domain : Nat → Prop) (v : Registers) (pc : Nat)
    (m : RAM) (result : Option Bytes) (back : Cpu) :=
  ∃ z, Stable v z m ∧ PolicyOp.Answer text domain back v pc z result.isSome ∧
    ∀ xs, result = some xs → SourceOp.Borrow domain z (v 28) xs

private theorem one (svc : Link.Services) (v : Registers) (parts : List Bytes)
    (i n : Nat) (value : Bytes) :
    VM.chainRounds svc.context parts.flatten (v 17) (v 14) i (n+1) value =
      let bytes := digest svc v parts i value
      if bytes.length = 32 then
        VM.chainRounds svc.context parts.flatten (v 17) (v 14) (i+1) n (bytes.take (v 14))
      else none := by
  by_cases ok : (digest svc v parts i value).length = 32
  · rw [if_pos ok]
    unfold digest at ok
    simp only [VM.chainRounds, VM.hashN, guard, beq_iff_eq, if_pos ok]
    rfl
  rw [if_neg ok]
  unfold digest at ok
  simp only [VM.chainRounds, VM.hashN, guard, beq_iff_eq, if_neg ok]
  rfl

theorem Current.run (h : Setup domain svc v pc table m parts seed)
    (layout : Layout (loadLinked text 0) helper) (code : LoopCode (loadLinked text 0) helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (helper+31) w a)
    (active : Active domain v w pc a i) (cur : Current domain v m a value)
    (n : Nat) (total : i+(n+1) = v 16) :
    Link.ThroughServices text domain svc (Result text domain v pc m
      (VM.chainRounds svc.context parts.flatten (v 17) (v 14) i (n+1) value)) s := by
  induction n generalizing s w a i fuel value with
  | _ =>
    rw [one]
    let bytes := digest svc v parts i value
    have order : i < v 16 := by omega
    refine (cur.invoke h code image hit active order).bind ?_
    rintro back ⟨t,z,live,write,check⟩
    by_cases len : bytes.length = 32
    case neg =>
      rw [if_neg len] at check ⊢
      exact .done ⟨z, cur.written h write, live.toFrame.fail layout image check,
        fun _ eq => by contradiction⟩
    rw [if_pos len] at check ⊢
    have := h.size
    have := h.hi
    have := h.stack.top
    have := h.stack.fits 2
    have src := write.borrow (by omega)
      (fun j lo hi => h.stack.mapped j (by omega) (by omega)) len
    refine (code.copyStep svc image check live h.lo (by omega) h.room h.dest h.size
      order h.stop src len).bind ?_
    rintro next ⟨u,nextLive,copy,branch⟩
    have nextState := cur.advance h write len copy
    first
    | rw [if_neg (by omega)] at branch
      rw [VM.chainRounds]
      exact .done ⟨_,nextState.saved,nextLive.success layout image branch,
        fun _ eq => by cases eq; exact copy⟩
    | rw [if_pos (by omega)] at branch
      apply_assumption <;> first | exact branch | exact nextLive | exact nextState | omega

theorem Setup.run (h : Setup domain svc v pc table m parts seed)
    (layout : Layout (loadLinked text 0) helper) (code : LoopCode (loadLinked text 0) helper)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel helper v m) :
    Link.ThroughServices text domain svc (Result text domain v pc m
      (VM.chainRounds svc.context parts.flatten (v 17) (v 14) (v 15) (v 16 - v 15) seed)) s := by
  have := h.lo
  have := h.hi
  have := h.order
  obtain ⟨_, live, step⟩ :=
    layout.enter image hit h.stack (by omega) h.room h.bound h.low h.high h.order
  rw [show v 16 - v 15 = (v 16 - v 15 - 1)+1 by omega]
  exact h.start.run h layout code image step live _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp.Rounds
