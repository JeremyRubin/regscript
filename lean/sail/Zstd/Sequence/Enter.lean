import Zstd.Build.Direct

/-! Factor rejection before the first table call out of the proofs
    for individual tables and the whole sequence header. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem modePresent {room : Nat} {head : Byte} {tail : List Byte}
    (ok : ¬Block.badSequence room head tail) :
    ∃ mode, tail[Block.directExtra head]? = some mode := by
  unfold Block.badSequence at ok
  unfold Block.directExtra
  by_cases short : head.toNat < 128
  · rw [if_pos short] at ok ⊢
    match tail with
    | [] => exact False.elim (ok trivial)
    | mode::_ => exact ⟨mode,rfl⟩
  rw [if_neg short] at ok ⊢
  by_cases wide : head.toNat = 255
  · rw [if_pos wide] at ok ⊢
    match tail with
    | [] | [_] | [_,_] => exact False.elim (ok trivial)
    | _::_::mode::_ => exact ⟨mode,rfl⟩
  rw [if_neg wide] at ok ⊢
  match tail with
  | [] | [_] => exact False.elim (ok trivial)
  | _::mode::_ => exact ⟨mode,rfl⟩

open Classical in
theorem zstdEnterSequences {α : Type} (read : Nat → ByteArray → Option α)
    (post : Option α → Cpu → Prop) {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
    {pc n tag : Nat} {f : RunForm} {head : Byte} {tail data : List Byte}
    (entry : Ready s v (ptr ZstdPC.raw)) (ram : Covers s m domain) (link : v 1 = address pc)
    (h : LiteralEntry domain v m (f.header tag n ++ (data ++ head::tail)))
    (space : DirectStorage domain v m) (plain : tag ≤ 1) (fits : n < f.capacity)
    (payload : data.length = if tag = 0 then n else 1)
    (many : head.toNat ≠ 0)
    (reject : ∀ back, DirectFailure domain v pc back → post none back)
    (enter : ∀ {back w u t a}, DirectFirst domain v m w u t a → v 11 ≤ u 11 → u 12 ≤ v 14 →
      Block.literalCount u (frameRAM v a) = n →
      Block.sequenceCount u (frameRAM v a) = Block.directCount head tail →
      Link.AtPC text domain back 240 ZstdPC.table t (Block.tableRAM u (frameRAM v a)) →
      Link.ThroughFills text domain (post (read (Block.modeByte u (frameRAM v a))
        (Block.llInput u (frameRAM v a)))) back) :
    let body := f.header tag n ++ (data ++ head::tail)
    let decoded := if v 14 < body.length ∨ Block.badSequence (v 14-n) head tail then none
      else tail[Block.directExtra head]?.bind fun mode =>
        read mode.toNat (Block.directTail head tail)
    Link.ThroughFills text domain (post decoded) s := by
  intro body
  dsimp only
  split
  · next bad =>
    rcases bad with large | malformed
    · have invalid : prefixResult (v 11) (sizeField (v 14) ++ body) ≠ v 14 := by
        have := h.space
        have := h.dataAbove
        have := h.size
        rw [(sizeField.shape h.small).result h.small (by omega) (by omega), if_neg (by omega)]
        omega
      apply (zstdMismatch entry ram link h.toDirectEntry h.source invalid).map
      rintro back ⟨_,r,_,kept,status,done⟩
      exact reject back ⟨_,r,_,kept,status,done⟩
    apply (zstdMalformedSequence entry ram link h plain fits payload many malformed).map
    rintro back ⟨r,z,kept,status,done⟩
    exact reject back ⟨_,r,z,kept,status,done⟩
  next good =>
    have size : body.length ≤ v 14 := by omega
    have valid : ¬Block.badSequence (v 14-n) head tail := mt Or.inr good
    obtain ⟨mode,present⟩ := modePresent valid
    rw [present,Option.bind_some]
    apply Link.ThroughFills.bind (zstdToFirst entry ram h space plain fits payload many
      present size valid)
    rintro back ⟨w,u,t,a,ctx,byte,suffix,base,bound,literals,num,hit⟩
    rw [← suffix,← byte]
    exact enter ctx base bound literals num hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
