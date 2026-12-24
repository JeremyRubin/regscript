import BatchPaymentWrite

/-! Join borrowed literals to execution pricing. The value passed
  to the write helper is the checked rs_take span, including the
  empty-span convention. Invalid spans return before payment. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.Charge

variable {domain : Nat → Prop} {v w t u r : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {l : Site} {pc p n d ptr fuel writePC index : Nat}
  {work : Work} {calls : UInt32}

variable {len reader take : Nat} {bs tail rest : List UInt8}

def PaidLiteral (text : List Nat) (domain : Nat → Prop) (s : Cpu) (l : Site)
    (writePC : Nat) (v : Registers) (pc d index ptr p len n : Nat)
    (a : RAM) (rest : List UInt8) (work : Work) :=
  if n ≤ 520 ∧ n ≤ rest.length then
    let m := subspan v p len n rest a
    Operands domain v d p len m (rest.drop n) ∧
    PaymentResult text domain s l writePC v pc d index ptr (RVReader.borrowed p (len-rest.length))
      n m work
  else CallResult text domain s v pc a false

theorem PairResult.payLiteral
    (pair : PairResult text domain s l v index ptr pc d p len fuel a bs)
    (arg : ArgumentCode text l reader take) (code : Payment (loadLinked text 0) l writePC)
    (stack : Mapped domain 176 (base v)) (exec : v 13 = 0) (small : index < 2^64)
    (meter : Receipt domain v a work calls)
    (first : ReleaseBatch.u32 bs = some (0,tail)) (second : ReleaseBatch.u32 tail = some (n,rest)) :
    (∀ cursors, ReleaseBatch.readArg cursors bs = if n ≤ 520 ∧ n ≤ rest.length then
      some (.literal (rest.take n), rest.drop n) else none) ∧
    PaidLiteral text domain s l writePC v pc d index ptr p len n a rest work := by
  obtain ⟨read, result⟩ := pair.literal arg.literal arg.span arg.ids arg.pop stack first second
  refine ⟨read, ?_⟩
  unfold LiteralResult at result
  unfold PaidLiteral
  split
  · rename_i valid
    rw [if_pos valid] at result
    obtain ⟨input, pointer, length, w, active, idx, desc, hit⟩ := result
    rw [if_pos exec] at hit
    have top := active.frame.top
    rw [active.sp] at top
    have paid := code.run arg.span.toImage arg.ids arg.pop hit active
      ⟨stack, pointer, length, valid.1⟩
      (meter.keep (fun k away cursor => subspan_outside _ _ _ _ _ _ _ cursor (by omega)))
      (by rw [idx]; exact small)
    rw [idx, desc] at paid
    exact ⟨input, paid⟩
  rename_i bad
  rw [if_neg bad] at result
  obtain ⟨_, held, zero, back⟩ := result
  exact ⟨_, _, held, zero, back⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
