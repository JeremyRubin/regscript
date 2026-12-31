import ExecPolicyByteBinaryCode

/-! First select the common length, then enter the matching byte loop. -/
namespace RegScript.RV64.SailProof.PolicyOp.ByteOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier VM.CPolicyBytes

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a : RAM}
  {text : List Nat} {pc policy fuel i j k : Nat} {xs ys : Bytes} {kind : Kind}

theorem Ready.keep {t : Registers} (ready : Ready domain v w pc m i j xs ys)
    (held : Preserved w t) (right : t 10 = w 10) (left : t 11 = w 11) (len : t 13 = w 13) :
    Ready domain v t pc m i j xs ys :=
  ⟨ready.toActive.keep held (fun _ _ _ => rfl), ready.first, ready.second,
    ready.leftSafe, ready.rightSafe, right.trans ready.rightSize, left.trans ready.leftSize,
    len.trans ready.size, ready.bound⟩

theorem Ready.put14 (ready : Ready domain v w pc m i j xs ys) (n : Nat) :
    Ready domain v (put w 14 n) pc m i j xs ys :=
  ready.keep (.put_reg _ _ _ rfl) rfl rfl rfl

private theorem BinaryCode.shorter (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+487) w m)
    (ready : Ready domain v w pc m i j xs ys) :
    ∃ n t, Ready domain v t pc m i j xs ys ∧ t 12 = min xs.length ys.length ∧
      Link.AtPC text domain s n (policy+490) t m := by
  have := ready.bound
  have first := code.minimum rv w
  dsimp only at first
  have left : rv.plus (w 11) 0 = xs.length := by
    rw [ready.leftSize]
    exact Nat.mod_eq_of_lt (by omega)
  let u := put w 12 (rv.plus (w 11) 0)
  have keep : Ready domain v u pc m i j xs ys :=
    ready.keep (.put_reg _ _ _ rfl) rfl rfl rfl
  have := ready.leftSize
  have := ready.rightSize
  by_cases short : xs.length < ys.length
  · rw [if_pos (show w 11 < w 10 by omega)] at first
    refine ⟨_, u, keep, ?_, hit.then_tail image (k := 2) (by decide) first⟩
    exact left.trans (by omega)
  rw [if_neg (show ¬w 11 < w 10 by omega)] at first
  have next := (hit.then_tail image (k := 2) (by decide) first).then_tail image
    (k := 1) (by decide) (code.right rv u)
  refine ⟨_, put u 12 (rv.plus (u 10) 0),
    keep.keep (.put_reg _ _ _ rfl) rfl rfl rfl, ?_, next⟩
  change rv.plus (u 10) 0 = _
  rw [keep.rightSize, Nat.min_eq_right (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem BinaryCode.dispatch (code : BinaryCode (loadLinked text 0) policy)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (policy+487) w m)
    (ready : Ready domain v w pc m i j xs ys)
    (op : v 12 = kind.code.toNat) (binary : kind.binary = true) :
    ∃ n t, Ready domain v t pc m i j xs ys ∧ t 12 = min xs.length ys.length ∧
      Link.AtPC text domain s n (policy + binaryEntry kind) t m := by
  obtain ⟨_, u, start, len, atStart⟩ := code.shorter image hit ready
  let r := put u 14 (rv.plus 0 37)
  have test := code.xor rv u
  dsimp only at test
  rw [start.kind, op, show put u 14 (rv.plus 0 37) 14 = 37 from rfl] at test
  have keep : Ready domain v r pc m i j xs ys := start.put14 (rv.plus 0 37)
  by_cases isXor : kind = .xor
  · subst kind
    rw [if_pos (by decide)] at test
    exact ⟨_, _, keep, len, atStart.then_tail image (k := 2) (by decide) test⟩
  rw [if_neg (by cases kind <;> first | contradiction | decide)] at test
  have mask := code.mask rv r
  dsimp only at mask
  rw [keep.kind, op, show put r 14 (rv.plus 0 38) 14 = 38 from rfl] at mask
  have step := atStart.then_tail image (k := 2) (by decide) test
  refine ⟨_, _, keep.put14 (rv.plus 0 38), len, step.then_tail image (k := 2) (by decide) ?_⟩
  cases kind with
  | xor | invert | reverse => contradiction
  | and => rw [if_neg (by decide)] at mask; exact mask
  | or => rw [if_pos (by decide)] at mask; exact mask

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ByteOp
