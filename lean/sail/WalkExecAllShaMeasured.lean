import WalkExecAllShaLength
import WalkExecAllShaStart

/-! The length loop stops immediately for an empty vector, including one produced by a plural selector. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {s : Cpu} {t u : Registers}
  {z m : RAM} {fuel ext : Nat}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {xs : Bytes} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {ptr : Nat}
variable {parts : List Bytes} {raw : Bytes}

theorem streamMeasured (code : Stream.ChargeCode (loadLinked e.text 0) ext)
    (image : Link.Image e.text)
    (enter : Link.AtPC e.text e.domain s fuel
      (if parts.length = 0 then ext+260 else ext+253) v m)
    (next : ExtensionOp.Frame e.domain t v (e.start+144) m)
    (machine : v 8 = t 10) (dst : v 9 = t 13)
    (count : v 18 = parts.length) (size : v 19 = raw.length)
    (sh : v 11 = 8*parts.length)
    (initial : v 10 = raw.length-40+(if f.framed then 8*parts.length else 0))
    (live : StreamFrame e.domain t u (e.start+144) m f)
    (span : StreamSpan e t m ptr raw)
    (table : StreamTable e t m parts) :
    ∃ v n, StreamReady e t v m f ptr raw parts ∧
      Link.AtPC e.text e.domain s n (ext+260) v m := by
  have bound := table.bound
  cases parts with
  | nil =>
    simp only [List.length_nil, if_true] at enter
    exact ⟨v, _, ⟨next, machine, dst, count, size, sh, initial, live.fields, span⟩, enter⟩
  | cons x xs =>
    rw [if_neg (by simp)] at enter
    have start := enter.then_tail image (by decide) (code.bound rv v)
    let r := boundRegs rv v
    have := next.stack.top
    have := next.stack.fits 2
    have first : r 12 = ExtensionOp.base t+192+8 := by
      change rv.plus (v 2) 200 = _
      rw [next.sp]; exact Nat.mod_eq_of_lt (by omega)
    have last : r 13 = ExtensionOp.base t+192+8+16*(xs.length+1) := by
      change rv.plus (r 12) (rv.left (v 18) 4) = _
      rw [first, count, (show ∀ i : Fin 65, rv.left i.val 4 = 16 * i.val by decide +kernel) ⟨(x::xs).length,by omega⟩]
      simp only [List.length_cons] at bound ⊢
      exact Nat.mod_eq_of_lt (by omega)
    have len := descriptorLength table.table
    rw [List.flatten_cons, List.length_append] at len
    rw [List.length_cons] at bound len
    have := span.bounds
    obtain ⟨z, _, kept, headers, amount, done⟩ :=
      lengthLoop (acc := raw.length-40+(if f.framed then 8*(x::xs).length else 0))
        code image start next.stack table.table (by omega) (by omega)
        (by simp only [List.length_cons]; split <;> omega) first last initial
    have held : Preserved v r :=
      ((Preserved.put_reg v 12 _ rfl).trans (.put_reg _ 13 _ rfl)).trans (.put_reg _ 13 _ rfl)
    have safe := held.trans kept
    refine ⟨_, _, ⟨next.keep safe (fun _ _ _ => rfl), (safe 8 rfl).trans machine,
      (safe 9 rfl).trans dst, (safe 18 rfl).trans count, (safe 19 rfl).trans size, headers.trans sh, ?_, live.fields, span⟩, done⟩
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc]; exact amount

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
