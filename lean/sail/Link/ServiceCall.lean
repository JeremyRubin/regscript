import Link.Digest
import RegScript.Base

/-! Require the actual RV64 calling convention and the same domain
  and signature verdicts or digest as the host, with a realizable reply. -/
namespace RegScript.RV64.SailProof.Link

noncomputable section

set_option maxRecDepth 2048
set_option maxHeartbeats 1200000

/-- The return address, status and allowed memory changes are fixed
    by the actual arguments and the embedding's callbacks. -/
inductive ServiceCall (h : Services) (domain : Nat → Prop) (w : Registers) (m : RAM)
    (pc : Nat) : Nat → Bool → (RAM → Prop) → Prop where
  | digest {parts : List Bytes} :
      w 1 = address pc → w 10 = h.user → w 11 = 0 → w 13 = parts.length →
      DigestInput domain m (w 12) (w 14) parts →
      ServiceCall h domain w m pc h.digestPC
        (decide ((h.context.sha256 parts.flatten).length = 32))
        (outputRAM m (w 14) 32 (h.context.sha256 parts.flatten))
  | sighash {site : UInt32} {flag : UInt8} :
      w 1 = address pc → w 10 = h.user → w 11 = flag.toNat → w 12 = rv.signed 32 site.toNat →
      w 13+32 ≤ 2^64 → Mapped domain 32 (w 13) →
      ServiceCall h domain w m pc h.sighashPC
        (decide (((h.context.sighash site.toNat flag).getD []).length = 32))
        (outputRAM m (w 13) 32 ((h.context.sighash site.toNat flag).getD []))
  | chain {target out first stop width size : Nat} {parts : List Bytes} {seed : Bytes} :
      h.chainPC = some target → w 1 = address pc → w 10 = h.user →
      w 12 = parts.length → w 14 = size → w 15 = first → w 16 = stop → w 17 = width →
      Mapped domain 8 (w 2) → readLE m 8 (w 2) = out →
      DigestInput domain m (w 11) out parts → SourceOp.Borrow domain m (w 13) seed →
      (w 13+seed.length ≤ out ∨ out+32 ≤ w 13) →
      first < stop → stop ≤ 255 → 1 ≤ width → width ≤ 8 → 1 ≤ size → size ≤ 32 →
      seed.length = size → parts.length ≤ 62 → parts.flatten.length+width+size ≤ 1024 →
      ServiceCall h domain w m pc target
        (VM.chainRounds h.context parts.flatten width size first (stop-first) seed).isSome
        (outputRAM m out size
          ((VM.chainRounds h.context parts.flatten width size first (stop-first) seed).getD []))
  | checkDomain {width : Nat} {fields : Bytes} :
      w 1 = address pc → w 10 = h.user → 1 ≤ width → width ≤ 66 →
      fields.length = 6*width → w 12 = fields.length+1 →
      SourceOp.Borrow domain m (w 11) (width.toUInt8::fields) →
      ServiceCall h domain w m pc h.domainPC (h.domain width fields) (fun a => a = m)
  | checkSignature {d : VM.Domain} {pk sig msg : Bytes} {out : Nat} :
      w 1 = address pc → w 10 = h.user → Curve domain m (w 11) d →
      SourceOp.Borrow domain m (w 12) pk → w 13 = pk.length →
      SourceOp.Borrow domain m (w 14) sig → w 15 = sig.length →
      SourceOp.Borrow domain m (w 16) msg → w 17 = msg.length →
      Mapped domain 8 (w 2) → readLE m 8 (w 2) = out → Mapped domain 1 out →
      ServiceCall h domain w m pc h.schnorrPC (h.schnorr d pk sig msg).isSome
        (predicateRAM m out (h.schnorr d pk sig msg))

variable {h : Services} {domain : Nat → Prop} {s : Cpu} {text : List Nat}
  {w : Registers} {m : RAM} {pc target fuel : Nat} {status : Bool} {change : RAM → Prop}

theorem ServiceCall.link (call : ServiceCall h domain w m pc target status change) :
    w 1 = address pc := by
  cases call <;> assumption

theorem ServiceCall.resume (call : ServiceCall h domain w m pc target status change)
    (hit : AtPC text domain s fuel target w m) :
    ∃ back t a, Ready back t (ptr pc) ∧ Covers back a domain ∧ Restores w t ∧
      t 10 = status.toNat ∧ change a := by
  obtain ⟨a,legal⟩ : ∃ a, change a := by
    cases call with
    | digest | sighash | chain => exact outputRAM.exists _ _ _ _
    | checkDomain => exact ⟨_,rfl⟩
    | checkSignature => exact predicateRAM.exists _ _ _
  obtain ⟨back,t,ready,data,held,bit⟩ :=
    hit.hostReturn a (show status.toNat < 2^64 by cases status <;> decide)
  rw [call.link] at ready
  exact ⟨back,t,a,ready,data,held,bit,legal⟩

/-- Memory-only proofs can run unchanged between service calls.
    Each continuation must work for every legal host reply. -/
inductive ThroughServices (text : List Nat) (domain : Nat → Prop) (h : Services)
    (post : Cpu → Prop) : Cpu → Prop where
  | done {s : Cpu} : post s → ThroughServices text domain h post s
  | memory {s : Cpu} {mid : Cpu → Prop} : ThroughMemory text domain mid s →
      (∀ t, mid t → ThroughServices text domain h post t) → ThroughServices text domain h post s
  | call {s : Cpu} {fuel target : Nat} {w : Registers} {m : RAM} {pc : Nat}
      {status : Bool} {change : RAM → Prop} :
      AtPC text domain s fuel target w m → ServiceCall h domain w m pc target status change →
      (∀ back t a, Ready back t (ptr pc) → Covers back a domain → Restores w t →
        t 10 = status.toNat → change a → ThroughServices text domain h post back) →
      ThroughServices text domain h post s

variable {post other : Cpu → Prop}

theorem ThroughMemory.services (run : ThroughMemory text domain post s) :
    ThroughServices text domain h post s := .memory run (fun _ live => .done live)

theorem ThroughServices.bind (run : ThroughServices text domain h post s)
    (step : ∀ t, post t → ThroughServices text domain h other t) :
    ThroughServices text domain h other s := by
  induction run with
  | done live => exact step _ live
  | memory path _ ih => exact .memory path ih
  | call hit args _ ih => exact .call hit args ih

theorem ThroughServices.map (run : ThroughServices text domain h post s)
    (step : ∀ t, post t → other t) : ThroughServices text domain h other s :=
  run.bind fun t live => .done (step t live)

theorem ThroughServices.nonempty (run : ThroughServices text domain h post s) :
    ∃ t, post t := by
  induction run with
  | done live => exact ⟨_,live⟩
  | memory path _ ih =>
    obtain ⟨back,live⟩ := path.nonempty
    exact ih back live
  | call hit args _ ih =>
    obtain ⟨back,t,a,ready,data,held,bit,legal⟩ := args.resume hit
    exact ih back t a ready data held bit legal

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Link
