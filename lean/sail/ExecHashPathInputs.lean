import ExecHashFrame
import Link.Digest
import RegScript.Base

/-! The leaf input has four spans. Every level reuses the first
  three descriptors and places its two children in the remaining slots. -/
namespace RegScript.RV64.SailProof.HashOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v : Registers} {m : RAM}
  {pre node left right : Bytes} {pc width h index : Nat}

/-- A single pointer and length pair which remains readable when the
    service writes its 32-byte output. Empty spans require no separation. -/
def PathSpan (domain : Nat → Prop) (v : Registers) (m : RAM) (off : Nat) (xs : Bytes) :=
  ∃ p, readLE m 8 (base v+off) = p ∧ readLE m 8 (base v+off+8) = xs.length ∧
    SourceOp.Borrow domain m p xs ∧ (p+xs.length ≤ base v+152 ∨ base v+184 ≤ p ∨ xs = [])

structure PathPrefix (domain : Nat → Prop) (v : Registers) (m : RAM)
    (pre : Bytes) (width h index : Nat) : Prop where
  preSpan : PathSpan domain v m 184 pre
  height : PathSpan domain v m 200 (VM.bigEndian h width)
  address : PathSpan domain v m 216 (VM.bigEndian index width)

private theorem pathInputs {parts : List Bytes} (stack : Stack domain v pc)
    (bound : parts.length ≤ 5)
    (spans : ∀ j bs, parts[j]? = some bs → PathSpan domain v m (184+16*j) bs) :
    Link.DigestInput domain m (base v+184) (base v+152) parts := by
  have := stack.top
  have := stack.fits 2
  refine ⟨by omega,fun i lo hi => stack.mapped i (by omega) (by omega),by omega,
    fun i lo hi => stack.mapped i (by omega) (by omega),by omega,?_⟩
  intro j bs found
  rw [Nat.add_assoc (base v) 184 (16*j)]
  exact spans j bs found

theorem PathPrefix.leaf (head : PathPrefix domain v m pre width h index)
    (stack : Stack domain v pc) (span : PathSpan domain v m 232 node) :
    Link.DigestInput domain m (base v+184) (base v+152)
      [pre,VM.bigEndian h width,VM.bigEndian index width,node] := by
  apply pathInputs stack (by simp)
  intro j bs found
  match j with
  | 0 => cases found; exact head.preSpan
  | 1 => cases found; exact head.height
  | 2 => cases found; exact head.address
  | 3 => cases found; exact span
  | _+4 => contradiction

theorem PathPrefix.level (head : PathPrefix domain v m pre width h index)
    (stack : Stack domain v pc) (first : PathSpan domain v m 232 left)
    (second : PathSpan domain v m 248 right) :
    Link.DigestInput domain m (base v+184) (base v+152)
      [pre,VM.bigEndian h width,VM.bigEndian index width,left,right] := by
  apply pathInputs stack (by simp)
  intro j bs found
  match j with
  | 0 => cases found; exact head.preSpan
  | 1 => cases found; exact head.height
  | 2 => cases found; exact head.address
  | 3 => cases found; exact first
  | 4 => cases found; exact second
  | _+5 => contradiction

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp
