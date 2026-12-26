import Zstd.Huffman.QueueUpdate

/-! One request visits the active stream and recurses on the excess.
    Stopping exactly at a boundary includes the model's zero-byte
    request, so an empty terminal segment is handled uniformly. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

theorem copy_cons (small : tree.log ≤ 11) (old : ByteArray) (count available : Nat) :
    let n := min count available
    copy old count (stream tree input left available :: ss) =
      (partRead (Zstd.prepareTable tree.runs) tree.log input left old count available).bind
        (fun result => copy result.2 (count-n)
          (pendingStreams tree input result.1 (available-n) ss)) := by
  intro n
  simp only [copy,stream,Zstd.LiteralSource.read,guard,if_pos small,
    Zstd.grouped_eq _ _ _ _ _ _ small,partRead,bind,pure,Option.bind_some,Option.bind_assoc]
  cases e : Zstd.scalar (Zstd.prepareTable tree.runs) tree.log input left old
      (min count available) with
  | none => rfl
  | some pair =>
    obtain ⟨bits,out⟩ := pair
    by_cases last : available ≤ count
    · by_cases endOf : bits = 0 <;>
        simp [n,Nat.min_eq_right last,finished,endOf,pendingStreams]
    have lt := Nat.lt_of_not_ge last
    have nz : available-count ≠ 0 := by omega
    simp [n,Nat.min_eq_left (Nat.le_of_lt lt),lt,nz,pendingStreams,copy,
      stream,Zstd.LiteralSource.read,guard,small,Zstd.grouped_eq _ _ _ _ _ _ small,
      Zstd.scalar,show 0 < available-count by omega]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
