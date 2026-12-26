import Zstd.Paged.LiteralHistory

/-! A plain descriptor can hold more bytes than a particular request.
    Each iteration carries the unused suffix through unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}

variable {tag unused src start : Nat} {bytes seed : RAM}


def span (tag total : Nat) := if tag = 0 then total else 1
def sourceStep (tag n : Nat) := if tag = 0 then n else 0

structure Plain (domain : Nat → Prop) (w : Registers) (o : Output) (tag unused : Nat)
    (pos left src : Nat) (a bytes : RAM) : Prop where
  desc : Emit.Descriptor domain (w 12)
  pointer : readLE a 8 (w 12) = src
  kind : readLE a 4 (w 12+8) = tag
  count : readLE a 4 (w 12+12) = left+unused
  plain : tag ≤ 1
  small : left+unused < 2^31
  below : w 12+16 ≤ o.base
  top : src+span tag (left+unused) < 2^64
  source : Mapped domain (span tag (left+unused)) src
  out : src+span tag (left+unused) ≤ o.base ∨ o.base+131072 ≤ src
  record : src+span tag (left+unused) ≤ o.ptr ∨ o.ptr+184 ≤ src
  header : src+span tag (left+unused) ≤ w 12 ∨ w 12+16 ≤ src
  data : ∀ i, i < left → a (src + sourceStep tag i) = bytes (pos + i)

theorem Plain.input (plain : Plain domain w o tag unused pos left src a bytes)
    (space : Region domain w o) (p : Piece o pos left n)
    (r : Regs w u left) (dst : u 11+u 10 = o.address pos) (count : u 20 = n) :
    PlainInput domain u (o.install a pos) src (left+unused) tag := by
  have := p.fits
  have := p.range
  have := plain.top
  have := plain.out
  have := plain.below
  have := space.descRecord
  have := space.layout.bufferTop
  have := r.desc
  have source : span tag n ≤ span tag (left+unused) := by unfold span; split <;> omega
  refine ⟨by rw [r.desc]; exact plain.desc,?_,?_,?_,plain.plain,r.one,count.symm ▸ p.live,
    by omega,plain.small,by omega,by omega,?_,?_,?_⟩
  · rw [r.desc]
    exact (read_same _ _ (fun i l h => o.install_outside _ _ i (by omega))).trans plain.pointer
  · rw [r.desc]
    exact (read_same _ _ (fun i l h => o.install_outside _ _ i (by omega))).trans plain.kind
  · rw [r.desc]
    exact (read_same _ _ (fun i l h => o.install_outside _ _ i (by omega))).trans plain.count
  · exact fun i lo hi => space.layout.buffer i (by omega) (by omega)
  · rw [count]
    change Mapped domain (span tag n) src
    exact fun i lo hi => plain.source i lo (by omega)
  intro raw
  have : n ≤ span tag (left+unused) := by simp [span,raw]; omega
  omega

theorem Plain.written (plain : Plain domain w o tag unused pos left src a bytes)
    (p : Piece o pos left n)
    (dest : u 11+u 10 = o.address pos) (count : u 20 = n)
    (input : PlainInput domain u (o.install a pos) src (left+unused) tag) :
    ∀ i, i < n → plainRAM u (o.install a pos) src (left+unused) tag (o.address pos + i) =
      bytes (pos + i) := by
  have := p.fits
  have := plain.record
  intro i hi
  have within : sourceStep tag i < span tag (left+unused) := by unfold sourceStep span; split <;> omega
  rw [← dest,input.read i (by omega)]
  change o.install a pos (src + sourceStep tag i) = _
  rw [o.install_outside _ _ _ (by omega),plain.data i (by omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
