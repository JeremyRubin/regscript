import Zstd.Paged.LiteralCodedState

/-! The cursor postcondition after every fragment predicts exactly
    the same answer for the unsplit request. Failure on an early
    fragment therefore also rejects the whole request. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}

open Emit Zstd.LiteralSource

variable {work lo hi idx width : Nat} {tree : Zstd.Huffman}
  {ss : List Segment} {old data : ByteArray} {answer : Option (ByteArray × List Segment)}


variable {rest : List Segment} {seed : RAM} {prior : List Delivery}

private theorem continueCoded (space : CodedSpace domain w o work lo hi)
    (r : Regs w u left) (dst : u 11+u 10 = o.address pos) (count : u 20 = n)
    (p : Piece o pos left n) (fits : left ≤ remaining ss) (size : old.size = pos)
    (model : copy old left ss = answer) (copied : copy old n ss = some (data,rest))
    (append : Appended old data z (u 11+u 10) (u 20))
    (after : ∃ j, Queue domain z (u 9) (u 18) work lo hi tree j width rest) :
    Continue o (Coded domain w work lo hi tree width answer) pos left n (logical old) z := by
  have := p.fits
  rw [dst,count] at append
  have length := append.size
  rw [r.desc,r.frame] at after
  obtain ⟨j,q⟩ := after
  refine ⟨logical data,?_,?_,j,rest,data,space.keep q ?_,?_,?_,by omega,rfl⟩
  · rw [← size]
    exact logical_prefix append
  · intro i hi
    rw [← size,logical,append.bytes i hi,size]
    rfl
  · exact fun i away => store_outside _ _ _ _ _ (by omega)
  · have := copy_remaining copied
    omega
  rw [show left = n+(left-n) by omega,copy_append,copied] at model
  exact model

theorem coded (space : CodedSpace domain w o work lo hi) :
    Supply domain o w seed prior (Coded domain w work lo hi tree width answer)
      (fun _ _ => answer = none) := by
  rintro pos left a bytes pages n u _ _ ⟨idx,ss,old,q,fits,model,size,rfl⟩ p r dst count
  have := p.fits
  have installed : Queue domain (o.install a pos) (u 9) (u 18) work lo hi tree idx width ss := by
    rw [r.desc,r.frame]
    exact space.keep q (fun i away => o.install_outside _ _ i (by omega))
  refine .coded old installed (space.targetAt r p dst count) (by omega) ?_
  intro z _
  cases copied : copy old (u 20) ss with
  | none =>
    rw [count] at copied
    rw [show left = n+(left-n) by omega,copy_append,copied] at model
    exact model.symm
  | some pair =>
    obtain ⟨data,rest⟩ := pair
    rw [count] at copied
    exact continueCoded space r dst count p fits size model copied

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
