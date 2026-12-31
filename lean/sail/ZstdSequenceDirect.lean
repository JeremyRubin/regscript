import ZstdSequenceWire
import ZstdSequenceRun
import ZstdRepeatRun
import ZstdBlockDirect
import ZstdMismatch

/-! Lift sequence-header rejection from actual input bytes to a return
  from the public direct decoder. A body can also be rejected earlier
  if the size prefix or literal count fails its own bound. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}

theorem zstdMalformedSequence (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain)
    (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (many : head.toNat ≠ 0) (bad : Block.badSequence (v 14-n) head tail) :
    Link.ThroughFills text domain (fun back =>
      ∃ r z, Preserved v r ∧ r 10 = 0 ∧ Link.AtPC text domain back 278 pc r z) s := by
  let body := f.header tag n ++ (data ++ head::tail)
  have prefixEq : prefixResult (v 11) (sizeField (v 14) ++ body) =
      if body.length ≤ v 14 then v 14 else 0 := by
    have := h.space
    have := h.dataAbove
    exact (sizeField.shape h.small).result h.small (by omega)
      (by simp [body]; omega)
  by_cases admitted : body.length ≤ v 14
  case neg =>
    rw [if_neg admitted] at prefixEq
    have invalid : prefixResult (v 11) (sizeField (v 14) ++ body) ≠ v 14 := by
      rw [prefixEq]; exact Ne.symm h.size
    apply (zstdMismatch entry ram link h.toDirectEntry h.source invalid).map
    rintro back ⟨w, r, _, intact, status, returned⟩
    exact ⟨r, _, intact, status, returned.weaken 135⟩
  rw [if_pos admitted] at prefixEq
  apply (zstdToBlock entry ram h.toDirectEntry h.source prefixEq).map
  rintro back ⟨w, u, args, frame, call, hit⟩
  have layout := h.layout w (Nat.le_trans admitted h.small)
  obtain ⟨input, bytes⟩ := Block.LiteralInput.fromCall h layout frame call hit
  obtain ⟨raw, count, room, nonempty, malformed⟩ := Block.malformedAt plain fits payload
    bytes (call.len.trans layout.len) many (by rw [call.limit]; exact bad)
  by_cases enough : n ≤ u 14
  case neg =>
    have fail := Block.zstdBlockOverrun hit input call.link raw (.inl (by omega))
    obtain ⟨r, z, same, status, returned⟩ := Block.rejectedDirect h.toDirectEntry link
      args frame call fail
    exact ⟨r, z, same, status, returned.weaken 35⟩
  have mapped : Mapped domain 8 (u 10) := by
    rw [call.state]
    exact fun i lo hi => h.localStack i (by omega) (by omega)
  have run := Block.zstdBlockSequenceHeader hit input call.link raw (by omega)
    (by rw [call.limit]; exact h.small) room nonempty mapped (by rw [call.sp, call.state]; omega)
  rw [if_pos malformed] at run
  exact Block.rejectedDirect h.toDirectEntry link args frame call run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
