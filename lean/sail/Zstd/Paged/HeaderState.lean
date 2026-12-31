import Zstd.Paged.HeaderPlainWire
import Zstd.Paged.TablesState

/-! Boundary between literal setup and sequence decoding. The declared
    literal count is known before Huffman decoding, which may still fail
    later when the sequence loop asks for particular symbols. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Header

open Verifier Block
open Coded (bytes)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u t v j : Registers} {m a z : RAM}
  {fuel work pc base n : Nat} {prior tree : Option Zstd.Huffman}



structure Success (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat)
    (prior : Option Zstd.Huffman) (t : Registers) (z : RAM) (base : Nat) (tail : ByteArray)
    (p : Pending) (next : Option Zstd.Huffman) : Prop where
  sequence : Sequences.Entry domain u t z tail base p.count
  start : u 11 ≤ base
  stop : base+tail.size = u 11+u 12
  stored : p.Stored domain (Block.sp u) (u 10) work (u 11) (u 11+u 12) z
  table : Coded.Previous domain u z work next
  outside : Coded.Outside u work m z
  saved : ∀ i, Block.sp u+744 ≤ i → i < u 2 → z i = Block.saved u m i
  agree : wire u m prior = p.drain.map (fun lit => (lit,next,tail))

def Outcome (domain : Nat → Prop) (u : Registers) (m : RAM) (work pc : Nat)
    (prior : Option Zstd.Huffman) (s : Cpu) :=
  (wire u m prior = none ∧ Coded.Rejected domain u m work pc s) ∨
  ∃ k t z base tail p next, Success domain u m work prior t z base tail p next ∧
    Link.AtPC text domain s k (ZstdPC.block+130) t z

variable {tail : ByteArray} {p : Pending}

theorem Success.context (h : Success domain u m work prior t z base tail p tree)
    (ctx : Compressed domain u m work) : Compressed domain u z work := by
  have := ctx.frame
  have := ctx.above
  exact { ctx with base := (read_same _ _ fun i l r =>
    h.outside i (by omega) (by omega) (by omega)).trans ctx.base }

theorem Success.tables (h : Success domain u m work prior t z base tail p tree)
    (ctx : Compressed domain u m work) {seq : Zstd.SeqState} (old : Tables.Prior u work m seq) :
    Tables.Prior u work z seq := by
  have := ctx.frame
  have := ctx.above
  apply old.same <;> exact fun i lo hi => h.outside i (by omega) (by omega) (by omega)

theorem Success.rom (h : Success domain u m work prior t z base tail p tree)
    (ctx : Compressed domain u m work) {addr : Nat} {data : List Nat}
    (rom : Link.Rodata domain addr data m) (below : addr+data.length ≤ Block.sp u-320) :
    Link.Rodata domain addr data z := by
  have := ctx.frame
  have := ctx.above
  have := ctx.input.top
  exact ⟨rom.mapped,fun i small =>
    (h.outside _ (by omega) (by omega) (by omega)).trans (rom.bytes i small)⟩
end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Header
