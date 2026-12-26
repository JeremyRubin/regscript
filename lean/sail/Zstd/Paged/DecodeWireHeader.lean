import Zstd.Paged.DecodeWireState

/-! The linked header tests reject exactly the malformed block prefixes
    and overlong uncompressed blocks. Subsequent checks are performed
    by the compressed-block callee. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Decode

open Verifier
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {o : Output} {start count x : Nat} {input : ByteArray} {aux : Carry}
  {seed b : RAM} {c : Zstd.Cursor} {out made : Zstd.Bytes} {block : Zstd.Decoded}

theorem Active.header (act : Active o start input aux seed z c out)
    (fits : 3 ≤ input.size-c.offset) :
    Zstd.le input c.offset 3 = some (readLE z 3 (start+c.offset)) := by
  have short : c.offset+3 ≤ input.size := by omega
  simp only [Zstd.le,guard,short,↓reduceIte,pure,bind,Option.bind,Zstd.little,
    readLE,Nat.add_assoc]
  rw [act.bytes _ (by omega),act.bytes _ (by omega),act.bytes _ (by omega)]

private theorem Active.valid (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (parsed : Zstd.readBlock Zstd.wire true input c (limit o.size out.size) = some block) :
    Valid x (input.size-c.offset) (count+1) := by
  have fits : 3 ≤ input.size-c.offset := by
    apply Classical.byContradiction
    intro bad
    simp only [Zstd.readBlock,Zstd.le,guard,
      if_neg (show ¬ c.offset+3 ≤ input.size by omega),failure,bind,Option.bind] at parsed
    contradiction
  rw [Zstd.readBlock,if_pos rfl,act.header fits,← eq] at parsed
  by_cases good : x/2%4 ≠ 3 ∧ 0 < x/8 ∧ x/8 ≤ 16384
  case neg =>
    simp only [guard,if_neg good,failure,bind,pure,Option.bind] at parsed
    contradiction
  have bytes : payload x ≤ input.size-c.offset-3 := by
    apply Classical.byContradiction
    intro bad
    have short : ¬c.offset+3 + (if x/2%4 = 1 then 1 else x/8) ≤ input.size := by
      unfold payload kind Decode.size at bad
      omega
    simp only [Zstd.slice,guard,if_pos good,if_neg short,failure,bind,pure,Option.bind] at parsed
    contradiction
  exact ⟨by omega,fits,good.1,good.2.1,good.2.2,bytes⟩

def chunkBytes (input : ByteArray) (c : Zstd.Cursor) (x : Nat) :=
  input.extract (c.offset+3) (c.offset+3+payload x)

theorem Active.parse (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (ok : Valid x (input.size-c.offset) count) (bound : Nat) :
    Zstd.readBlock Zstd.wire true input c bound = (do
      let bytes := chunkBytes input c x
      let next := { c with offset := c.offset+3+payload x }
      if kind x = 2 then
        let (lit, tree, tail) ← Zstd.wireReadLiterals Zstd.bitRead bytes bound c.tree
        let (steps, state) ← Zstd.wireReadSequences Zstd.bitRead tail lit.size bound c.state
        return ⟨lit.data,steps,x%2 == 1,{next with tree,state}⟩
      guard (Decode.size x ≤ bound)
      if kind x = 1 then
        let value ← bytes[0]?
        return ⟨Array.replicate (Decode.size x) value,[],x%2 == 1,next⟩
      return ⟨bytes.data,[],x%2 == 1,next⟩) := by
  have good : x/2%4 ≠ 3 ∧ 0 < x/8 ∧ x/8 ≤ 16384 := ⟨ok.2.2.1,ok.2.2.2.1,ok.size⟩
  have bytes : c.offset+3 + (if x/2%4 = 1 then 1 else x/8) ≤ input.size := by
    have := ok.bytes
    unfold payload kind Decode.size at this
    have := ok.2.1
    omega
  rw [Zstd.readBlock,if_pos rfl,act.header ok.2.1,← eq]
  simp only [Zstd.slice,guard,if_pos good,if_pos bytes,bind,pure,Option.bind]
  rfl

theorem Active.shape (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (parsed : Zstd.readBlock Zstd.wire true input c (limit o.size out.size) = some block) :
    Accepted x (input.size-c.offset) (count+1) (limit o.size out.size) ∧
    block.next.offset = c.offset+3+payload x ∧ block.last = (x%2 == 1) := by
  have ok := act.valid (count := count) eq parsed
  rw [act.parse eq ok] at parsed
  dsimp only at parsed
  split at parsed
  · rename_i compressed
    simp [Option.bind_eq_some_iff] at parsed
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := parsed
    exact ⟨⟨ok,fun h => False.elim (h compressed)⟩,rfl,rfl⟩
  simp [guard,Option.bind_eq_some_iff] at parsed
  obtain ⟨fits,parsed⟩ := parsed
  refine ⟨⟨ok,fun _ => fits⟩,?_⟩
  split at parsed
  · simp [Option.bind_eq_some_iff] at parsed
    obtain ⟨_,_,rfl⟩ := parsed
    exact ⟨rfl,rfl⟩
  simp at parsed
  subst block
  exact ⟨rfl,rfl⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Decode
