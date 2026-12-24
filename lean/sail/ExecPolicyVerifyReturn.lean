import ExecPolicyVerifyFetch

/-! Resume the policy frame after rs_source. Preserve the saved
  registers and work fields across its two-word output. -/
namespace RegScript.RV64.SailProof.PolicyOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc policy fuel source operand addr p len : Nat}
  {sel : UInt8} {bs : List UInt8}

open WalkBatch CSource.Charge

variable {work : Work} {n : Nat}

def VerifyResult (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) (work : Work) (value : Option (List UInt8)) :=
  ∃ a, (∀ i, (i < base v+16 ∨ base v+32 ≤ i) → a i = m i) ∧
    match value with
    | none => Answer text domain s v pc a false
    | some xs =>
      if work.remaining.toNat < VM.units xs.length then Answer text domain s v pc a false
      else Answer text domain s v pc (receipt v a (bodyCost work (VM.units xs.length)))
        (ReleaseWords.truth xs)

theorem VerifyCall.finish {value : Option (List UInt8)}
    (call : VerifyCall domain v t pc policy sel m)
    (code : VerifyCode (loadLinked text 0) policy operand)
    (layout : Layout (loadLinked text 0) policy) (image : Link.Image text)
    (data : VerifyMachine domain v m work)
    (read : SourceOp.Reads text domain s t (policy+144) m value) :
    VerifyResult text domain s v pc m work value := by
  cases value with
  | none =>
    obtain ⟨_, w, kept, zero, hit⟩ := read
    have status := code.status w
    rw [if_pos zero] at status
    exact ⟨m, fun _ _ => rfl, code.abort layout image (hit.then_tail image (by decide) status)
      (call.toFrame.keep kept (fun _ _ _ => rfl))⟩
  | some xs =>
    obtain ⟨p, ⟨_, w, kept, one, hit⟩, bytes, clear⟩ := read
    let a := SourceOp.output t p xs.length m
    have same (i : Nat) (away : i < base v+16 ∨ base v+32 ≤ i) : a i = m i :=
      SourceOp.output.keep (by rw [call.out]; omega)
    have status := code.status w
    rw [one, if_neg (by decide)] at status
    have room := bytes.room
    have := call.stack.top
    have := data.above
    have held : Frame domain v w pc a :=
      call.toFrame.keep kept (fun i lo hi => same i (by omega))
    have fields := SourceOp.output.fields (v := t) (m := m)
      (show p < 2^64 by omega) (show xs.length < 2^64 by omega)
    rw [call.out] at fields
    rw [call.machine] at clear
    exact ⟨a, same, code.charge layout image (hit.then_tail image (by decide) status) held
      ((kept 18 rfl).trans call.kind) ((kept 8 rfl).trans call.savedMachine)
      (data.keep (fun i lo hi => same i (by omega))) fields.1 fields.2 bytes clear⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp
