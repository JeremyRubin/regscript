import Zstd.Paged.LiteralPlainState

/-! The next descriptor follows the source pointer written by the
    machine. Future source bytes are disjoint from all three writes. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}

variable {tag unused src start : Nat} {bytes seed : RAM}


theorem Plain.after (plain : Plain domain w o tag unused pos left src a bytes)
    (space : Region domain w o) (p : Piece o pos left n) (r : Regs w u left)
    (dst : u 11+u 10 = o.address pos) (count : u 20 = n)
    (input : PlainInput domain u (o.install a pos) src (left+unused) tag) :
    Plain domain w o tag unused (pos+n) (left-n) (src + sourceStep tag n)
      (o.after (plainRAM u (o.install a pos) src (left+unused) tag) pos n) bytes := by
  have := p.fits
  have := p.range
  have := space.descRecord
  have := r.desc
  have := plain.top
  have := plain.out
  have := plain.header
  have := plain.record
  have := plain.small
  have delta : sourceStep tag n + span tag (left-n+unused) = span tag (left+unused) := by
    unfold sourceStep span
    split <;> omega
  let z := plainRAM u (o.install a pos) src (left+unused) tag
  have header (i : Nat) (lo : w 12 ≤ i) (hi : i < w 12+16) :
      o.after z pos n i = z i := store_outside _ _ _ _ _ (by omega)
  refine ⟨plain.desc,?_,?_,?_,plain.plain,by omega,plain.below,by omega,
    fun i l h => plain.source i (by omega) (by omega),by omega,by omega,by omega,?_⟩
  · have ptr := input.sourceAfter
    rw [r.desc,count] at ptr
    exact (read_same _ _ fun i l h => header i l (by omega)).trans ptr
  · have kind := input.kind
    rw [r.desc] at kind
    refine (read_same _ _ ?_).trans kind
    intro i lo hi
    have := input.above
    rw [header i (by omega) (by omega)]
    exact plainRAM.outside _ _ _ _ _ i (by omega) (by omega) (by omega)
  · have size := input.countAfter
    rw [r.desc,count,show left+unused-n = left-n+unused by omega] at size
    exact (read_same _ _ fun i l h => header i (by omega) (by omega)).trans size
  intro i hi
  have inside : sourceStep tag (n + i) < span tag (left+unused) := by
    unfold sourceStep span
    split <;> omega
  have add : src + sourceStep tag n + sourceStep tag i = src + sourceStep tag (n + i) := by
    unfold sourceStep
    split <;> omega
  rw [add,Nat.add_assoc pos n i,Output.after,store_outside _ _ _ _ _ (by omega),
    plainRAM.outside _ _ _ _ _ _ (by omega) (by omega) (by omega),
    o.install_outside _ _ _ (by omega),plain.data _ (by omega)]

def Uncoded (domain : Nat → Prop) (w : Registers) (o : Output)
    (tag unused start src : Nat) (expected : RAM) : Input :=
  fun pos left a bytes => start ≤ pos ∧ bytes = expected ∧
    Plain domain w o tag unused pos left (src + sourceStep tag (pos-start)) a bytes

theorem uncoded (space : Region domain w o) {prior : List Delivery} :
    Supply domain o w seed prior (Uncoded domain w o tag unused start src bytes)
      (fun _ _ => False) := by
  rintro pos left a data events n u _ _ ⟨before,same,plain⟩ piece regs dst count
  have h := plain.input space piece regs dst count
  refine .plain h ⟨data,fun _ _ => rfl,plain.written piece dst count h,by omega,same,?_⟩
  rw [show src + sourceStep tag (pos+n-start) =
    src + sourceStep tag (pos-start) + sourceStep tag n by unfold sourceStep; split <;> omega]
  exact plain.after space piece regs dst count h

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
