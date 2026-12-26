import Zstd.Paged.WireBlock

/-! The compressed block consumed by the outer P2 loop has the same
    output, successor state and trace as the interleaved execution.
    Recovering its literal array only matters on success. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Zstd (Bytes Tables States Recent SeqState seqLoop seqStep seqOps bitRead wireCopy)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {o : Output} {input tail data : ByteArray} {p : Pending} {out lit : Bytes}
  {tables : Tables} {states : States} {recent : Recent} {prior : SeqState}
  {count left room used : Nat}

theorem cursorBlock_drains {made : Bytes} {state : SeqState} {steps : List ZstdBounds.Sequence}
    (valid : prior.Valid) (ok : cursorBlock o tail p out prior = some (made,state,steps)) :
    ∃ lit, p.drain = some lit := by
  cases full : p.drain with
  | some lit => exact ⟨_,rfl⟩
  | none => rw [cursorBlock_reject valid full] at ok; contradiction

namespace Decode

variable {start x : Nat} {c : Zstd.Cursor} {z seed : RAM} {aux : Carry}
  {tree : Option Zstd.Huffman}

theorem Active.badLiterals (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (ok : Valid x (input.size-c.offset) count) (coded : kind x = 2)
    (bad : Zstd.wireReadLiterals bitRead (chunkBytes input c x)
      (limit o.size out.size) c.tree = none) :
    one o input c out = none := by
  rw [one,act.parse eq ok]
  simp only [if_pos coded,bad]
  rfl

theorem Active.compressed (act : Active o start input aux seed z c out)
    (eq : x = readLE z 3 (start+c.offset))
    (ok : Valid x (input.size-c.offset) count) (coded : kind x = 2)
    (valid : c.state.Valid) (plan : p.Valid)
    (literals : Zstd.wireReadLiterals bitRead (chunkBytes input c x)
      (limit o.size out.size) c.tree = p.drain.map (fun lit => (lit,tree,tail))) :
    one o input c out =
      (cursorBlock o tail p out c.state).bind fun (made,state,steps) =>
        p.drain.map fun lit =>
          (⟨lit.data,steps,x%2 == 1,⟨c.offset+3+payload x,tree,state⟩⟩,made) := by
  rw [one,act.parse eq ok,cursorBlock_eq valid plan]
  simp only [if_pos coded,literals]
  cases p.drain with
  | none => rfl
  | some lit =>
    simp only [Option.map_some,bind,pure,Option.bind_some,Option.bind_assoc,Zstd.Decoded.trace,
      ByteArray.size_data]
    rfl

end Decode

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
