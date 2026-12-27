import ExecPolicySchnorrService
import ExecPolicySchnorrPrice
import ExecPolicyPairPaid

/-! Preserve the host slots, curve fields and three possibly aliased
  byte spans through the debit and the stack argument store. -/
namespace RegScript.RV64.SailProof.PolicyOp.Schnorr

noncomputable section

set_option maxRecDepth 1536
set_option maxHeartbeats 1200000

open Verifier WalkBatch CSource.Charge

variable {domain : Nat → Prop} {s : Cpu} {v w t u : Registers} {m a : RAM}
  {text : List Nat} {pc policy fuel table cost target user key sig msg : Nat} {work : Work}

variable {h : Link.Services} {d : VM.Domain} {pk signature message : Bytes}
  {putBool p offset : Nat}

/-- Only the user slot and the signature slot are read from this table.
    Both stay outside the two counters updated by the charge. -/
structure Access (text : List Nat) (domain : Nat → Prop) (h : Link.Services)
    (v : Registers) (m : RAM) (d : VM.Domain) (table : Nat) : Prop where
  ptr : readLE m 8 (v 10+8) = table
  room : table+72 ≤ 2^64
  mapped : Mapped domain 72 table
  away : table+72 ≤ v 10+16 ∨ v 10+24 ≤ table
  context : readLE m 8 table = h.user
  target : readLE m 8 (table+64) = address h.schnorrPC
  external : (loadLinked text 0).length ≤ h.schnorrPC
  curve : Link.Curve domain m (v 10+320) d
  fields : ∀ i, readLE m 8 (v 10+328) ≤ i →
    i < readLE m 8 (v 10+328)+readLE m 8 (v 10+336) →
    (i < base v ∨ base v+8 ≤ i) ∧ (i < v 10+16 ∨ v 10+24 ≤ i)

theorem Access.tag (access : Access text domain h v m d table) :
    readLE m 4 (v 10+320) = SchnorrPrice.curveId d := by
  cases d with
  | named id => exact access.curve.fields.1
  | explicit n xs => exact access.curve.fields.2.2.2.1

theorem Access.loaded (access : Access text domain h v m d table) (next : Work) :
    readLE (receipt v m next) 8 table = h.user ∧
      readLE (receipt v m next) 8 (table+64) = address h.schnorrPC := by
  have := access.away
  exact ⟨(read_same _ _ (fun i lo hi => receipt_outside v m next i (by omega))).trans access.context,
    (read_same _ _ (fun i lo hi => receipt_outside v m next i (by omega))).trans access.target⟩

theorem Access.view (access : Access text domain h v m d table)
    (top : base v+624 = v 2) (above : v 2 ≤ v 10) (next : Work) :
    Link.Curve domain (argument v (receipt v m next)) (v 10+320) d := by
  apply access.curve.keep
  · intro i lo hi
    exact (store_outside _ _ _ _ _ (by omega)).trans (receipt_outside v m next i (by omega))
  intro i lo hi
  obtain ⟨slot,fee⟩ := access.fields i lo hi
  exact (store_outside _ _ _ _ _ slot).trans (receipt_outside v m next i fee)

theorem borrowed {xs : Bytes} (span : Pair.Span domain v m offset p xs)
    (safe : Pair.Retained v p xs) (top : base v+624 = v 2) :
    SourceOp.Borrow domain (argument v m) p xs := by
  apply span.value.keep
  intro i lo hi
  have := (safe (by omega)).1
  exact store_outside _ _ _ _ _ (by omega)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.Schnorr
