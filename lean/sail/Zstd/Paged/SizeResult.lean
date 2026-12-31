import Zstd.Paged.SizeCall

/-! The output word is committed only when both comparisons succeed.
    The parser may change the frame even when the query fails. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {u v w : Registers}
  {pc fuel : Nat} {body : List Byte}

def query (base out : Nat) (body : List Byte) :=
  let n := prefixResult base body
  if out ≠ 0 ∧ n ≠ 0 then some n else none

theorem query.value {base out n : Nat} (ok : query base out body = some n) :
    prefixResult base body = n := by
  unfold query at ok
  dsimp only at ok
  split at ok
  · exact Option.some.inj ok
  contradiction

def sizeRAM (v : Registers) (m : RAM) (body : List Byte) :=
  let a := parsed v m body
  match query (v 10) (v 12) body with
  | none => a
  | some n => storeLE a 8 (v 12) n

theorem sizeRAM.outside
    (k : Nat) (away : query (v 10) (v 12) body = none ∨ k < v 12 ∨ v 12+8 ≤ k) :
    sizeRAM v m body k = parsed v m body k := by
  unfold sizeRAM
  cases q : query (v 10) (v 12) body with
  | none => rfl
  | some n =>
    exact store_outside _ _ _ _ _ (away.resolve_left (by simp [q]))

private theorem decision (dst n : Nat) :
    rv.mask (rv.ltU 0 dst) (rv.ltU 0 n) = if dst ≠ 0 ∧ n ≠ 0 then 1 else 0 := by
  change (sltu 0 dst &&& sltu 0 n) = _
  by_cases a : dst = 0 <;> by_cases b : n = 0 <;> simp [sltu,a,b,Nat.pos_of_ne_zero]

theorem sizeTest (hit : Link.AtPC Verifier.text domain s 91 (ZstdPC.size+10) w (parsed v m body))
    (h : SizeInput domain v m body) (keep : Untouched v w)
    (stack : w 2 = sp v) (dst : w 8 = v 12) (value : w 10 = prefixResult (v 10) body) :
    let answer := query (v 10) (v 12) body
    (∀ n, answer = some n → readLE (sizeRAM v m body) 8 (v 12) = n) ∧
      ∃ u, Untouched v u ∧ u 2 = sp v ∧ u 10 = (if answer.isSome then 1 else 0) ∧
        Link.AtPC Verifier.text domain s 97 (ZstdPC.size+16) u (sizeRAM v m body) := by
  intro answer
  have code : SizeCode (loadLinked Verifier.text 0) ZstdPC.size ZstdPC.readPrefix := zstd_size
  have flag : test rv w 11 = if answer.isSome then 1 else 0 := by
    change rv.mask (rv.ltU 0 (w 8)) (rv.ltU 0 (w 10)) = _
    rw [dst,value,decision]
    unfold answer query
    dsimp only
    split <;> rfl
  have testRun := code.check rv w
  dsimp only at testRun
  rw [flag] at testRun
  have size : prefixResult (v 10) body < 2^64 := by
    obtain ⟨_,_,ready,_⟩ := hit
    obtain ⟨word,eq,_⟩ := ready.gprs 9
    change word.toNat = w 10 at eq
    rw [← value,← eq]
    exact word.isLt
  have saved : Link.AtPC Verifier.text domain s 96 (ZstdPC.size+15) (test rv w) (sizeRAM v m body) := by
    unfold sizeRAM
    unfold answer at testRun
    cases q : query (v 10) (v 12) body with
    | none =>
      rw [q,if_pos (by decide)] at testRun
      exact (hit.then_tail verifier_image (by decide) testRun).weaken 1
    | some n =>
      rw [q,if_neg (by simp)] at testRun
      have store := hit.then_tail verifier_image (by decide) testRun
      have ok := query.value q
      have := h.endPtr
      apply store.then_segment verifier_image (k := 1) (by decide)
      rw [code.save,show test rv w 8 = v 12 from dst,show test rv w 10 = n from value.trans ok,
        show rv.plus (v 12) 0 = v 12 from Nat.mod_eq_of_lt (by omega)]
      exact Link.Reaches.store rfl (Link.Reaches.tail _ _ _ _)
  have final := code.result rv (test rv w)
  rw [flag,show rv.plus (if answer.isSome then 1 else 0) 0 =
    (if answer.isSome then 1 else 0) from Nat.mod_eq_of_lt (by split <;> decide)] at final
  refine ⟨?_,put (test rv w) 10 (if answer.isSome then 1 else 0),?_,stack,rfl,
    saved.then_tail verifier_image (by decide) final⟩
  · intro n q
    unfold sizeRAM
    rw [show query (v 10) (v 12) body = some n from q]
    have ok := query.value q
    exact read_store _ _ _ _ (by omega)
  unfold test
  repeat first | exact keep | refine Untouched.update ?_ (by decide)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
