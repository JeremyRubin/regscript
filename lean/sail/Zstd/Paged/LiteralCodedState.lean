import Zstd.Paged.LiteralCodedSplit
import Zstd.Huffman.QueueZero

/-! Both compressed literal tags use the same queue. The frame,
    lookup table and bitstreams survive output-record updates. -/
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


structure CodedSpace (domain : Nat → Prop) (w : Registers) (o : Output)
    (work lo hi : Nat) : Prop extends Region domain w o where
  target : Targets domain (w 12) (w 10) work lo hi o.base 131072
  header : w 10+12 ≤ o.ptr ∨ o.ptr+184 ≤ w 10
  rows : work+9216 ≤ o.ptr ∨ o.ptr+184 ≤ work+5120
  input : hi ≤ o.ptr ∨ o.ptr+184 ≤ lo

theorem CodedSpace.targetAt (space : CodedSpace domain w o work lo hi)
    (r : Regs w u left) (p : Piece o pos left n) (dst : u 11+u 10 = o.address pos)
    (count : u 20 = n) :
    Targets domain (u 9) (u 18) work lo hi (u 11+u 10) (u 20) := by
  have := p.range
  rw [r.desc,r.frame,dst,count,← Nat.add_sub_of_le this.1]
  apply space.target.slice
  omega

theorem CodedSpace.keep (space : CodedSpace domain w o work lo hi)
    (q : Queue domain a (w 12) (w 10) work lo hi tree idx width ss)
    (same : ∀ i, i < o.ptr ∨ o.ptr+184 ≤ i → z i = a i) :
    Queue domain z (w 12) (w 10) work lo hi tree idx width ss := by
  have := space.descRecord
  have := space.header
  have := space.rows
  have := space.input
  apply q.same
  all_goals exact fun i l h => same i (by omega)

theorem CodedSpace.save (space : CodedSpace domain w o work lo hi)
    (q : Queue domain m (w 12) (w 10) work lo hi tree idx width ss) :
    Queue domain (Emit.saved w m) (w 12) (w 10) work lo hi tree idx width ss := by
  have := space.desc
  have := q.stack
  have := q.workspace
  have := q.buffer
  apply q.same
  all_goals exact fun i l h => space.stack.keep _ _ (by omega)

def logical (bs : ByteArray) : RAM := fun i => bs[i]?.getD 0

theorem logical_prefix (h : Appended old data z pos n) :
    ∀ i, i < old.size → logical old i = logical data i := by
  have := h.size
  intro i bound
  have prior := congrArg (fun bs : ByteArray => bs[i]?) h.prior
  change (data.extract 0 old.size)[i]? = _ at prior
  rw [getElem?_pos _ _ (by rw [ByteArray.size_extract]; omega),ByteArray.getElem_extract] at prior
  simp only [Nat.zero_add] at prior
  rw [logical,logical,← prior,getElem?_pos data i (by omega)]

def Coded (domain : Nat → Prop) (w : Registers) (work lo hi : Nat) (tree : Zstd.Huffman)
    (width : Nat) (answer : Option (ByteArray × List Segment)) : Input :=
  fun pos left a bytes => ∃ idx ss old,
    Queue domain a (w 12) (w 10) work lo hi tree idx width ss ∧
    left ≤ remaining ss ∧ copy old left ss = answer ∧ old.size = pos ∧ bytes = logical old

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
