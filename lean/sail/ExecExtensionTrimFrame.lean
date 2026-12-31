import ExecExtensionWords
import ExecExtensionTrimMath

namespace RegScript.RV64.SailProof.ExtensionOp.Trim

noncomputable section

open Verifier

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {domain : Nat → Prop} {v w t u : Registers} {m a z : RAM} {s : Cpu}
  {text : List Nat} {pc p len fuel start byte source word size : Nat}
  {sel : UInt8} {bs xs : Bytes} {value : Option Bytes}

variable {rowPtr first cap count front back pool banks id : Nat} {values : UInt8 → Option Bytes}


structure Bank (domain : Nat → Prop) (v : Registers) (rowPtr first cap count : Nat) (m : RAM) : Prop where
  room : rowPtr+24 ≤ 2^64
  mapped : Mapped domain 24 rowPtr
  afterStack : v 2 ≤ rowPtr
  away : rowPtr+24 ≤ v 11 ∨ v 11+24 ≤ rowPtr
  size : readLE m 4 (rowPtr+4) = cap
  start : readLE m 4 (rowPtr+8) = first
  length : readLE m 4 (rowPtr+12) = count
  pos : first < cap
  live : count ≤ cap
  limit : cap ≤ 520000

def Scope (v : Registers) (a m : RAM) :=
  Unchanged (v 2-96) (v 2) (v 11) a m

theorem Bank.keep (bank : Bank domain v rowPtr first cap count m) (same : Scope v a m) :
    Bank domain v rowPtr first cap count a := by
  have := bank.afterStack
  have := bank.away
  refine { bank with size := ?_, start := ?_, length := ?_ }
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans bank.size
  · exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans bank.start
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans bank.length

def Effect (v : Registers) (p len rowPtr : Nat) (m z : RAM) (bs : Bytes) : Option (Nat × Nat) → Prop
  | none => Scope v z m
  | some (i,n) => readLE z 4 (rowPtr+8) = i ∧ readLE z 4 (rowPtr+12) = n ∧
      OperandReader (v 11) p len z bs ∧
      ∀ k, (k < v 2-96 ∨ v 2 ≤ k) → (k < v 11+16 ∨ v 11+24 ≤ k) →
        (k < rowPtr+8 ∨ rowPtr+16 ≤ k) → z k = m k

def Result (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p len rowPtr : Nat) (m : RAM) (bs : Bytes) (answer : Option (Nat × Nat)) :=
  ∃ n t z, Preserved v t ∧ t 10 = answer.isSome.toNat ∧
    Link.AtPC text domain s n pc t z ∧ Effect v p len rowPtr m z bs answer

structure State (domain : Nat → Prop) (v w : Registers) (pc p len : Nat) (m a : RAM)
    (bs : Bytes) : Prop extends Nested.Frame domain v w 48 pc a where
  data : OperandReader (v 11) p len a bs
  same : Scope v a m
  header : v 2 ≤ v 11

theorem State.fits (h : State domain v w pc p len m a bs) : v 2 < 2^64 := by
  have := h.data.room
  have := h.header
  omega

theorem State.after (state : State domain v w pc p len m a bs) (held : Preserved w t) :
    State domain v t pc p len m a bs :=
  ⟨state.toFrame.keep (fun i _ q => held i q) (fun _ _ _ => rfl),
    state.data, state.same, state.header⟩

theorem Code.failure (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+40) w a)
    (h : State domain v w pc p len m a xs) (fail : w 10 = 0) :
    Result text domain s v pc p len rowPtr m bs none := by
  obtain ⟨t,held,status,done⟩ := h.finish (start := start+40) code.pop image hit h.fits
  exact ⟨_,t,a,held,status.trans fail,done,h.same⟩

theorem Code.rejecting (code : Code (loadLinked text 0) start word)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+39) w a)
    (h : State domain v w pc p len m a xs) :
    Result text domain s v pc p len rowPtr m bs none :=
  code.failure image (hit.then_tail image (by decide) (code.reject _))
    (h.after (.put_reg _ _ _ rfl)) rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Trim
