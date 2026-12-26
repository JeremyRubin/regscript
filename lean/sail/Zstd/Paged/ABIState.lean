import Zstd.Paged.DecodeWire
import Zstd.Paged.Area
import Zstd.Paged.CodedState
import Zstd.Paged.TablesState
import Zstd.Sequence.ResolveHistory
import RegScript.Zstd.Sequence.Tables

/-! The two paged callers share an output buffer, the frame containing
    the entropy state, and the block workspace. The planner additionally
    needs a two-byte table entry for each output page. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged

open Verifier Decode
open WordEncoding (Byte)

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure Storage (domain : Nat → Prop) (mode : Mode) (v : Registers) (m : RAM) : Prop where
  buffer : Decode.Buffer domain mode v
  top : v 13+131072 < 2^64
  above : v 2 ≤ v 10
  work : Mapped domain 9216 (v 10)
  limit : v 10+9216 < 2^64
  input : v 10+9216 ≤ v 11 ∨ v 11+v 12 ≤ v 10
  dest : v 10+9216 ≤ v 13 ∨ v 13+131072 ≤ v 10
  last : mode = .plan → v 10+9216 ≤ v 15 ∨ v 15+2*pages (v 14) ≤ v 10
  visit : mode = .visit → v 15 ≠ 0 → ∃ pc, v 15 = address pc
  room : 1168 ≤ mode.stack v-256
  stack : Mapped domain 1168 (mode.stack v-256-1168)
  rom : Link.Rodata domain dataAddress rodata m
  below : dataAddress+rodata.length ≤ mode.stack v-256-1168

structure Entropy (domain : Nat → Prop) (frame work : Nat) (m : RAM)
    (tree : Option Zstd.Huffman) (prior : Zstd.SeqState) : Prop where
  base : readLE m 8 frame = work
  rom : Link.Rodata domain dataAddress rodata m
  previous : ∀ u, u 10 = frame → Coded.Previous domain u m work tree
  tables : ∀ u, u 10 = frame → Tables.Prior u work m prior
  valid : prior.Valid
  positive : 0 < prior.recent.first
  recent : Block.RecentAt domain m frame prior.recent.first prior.recent.second prior.recent.third

def Executes (domain : Nat → Prop) (mode : Mode) (v : Registers) (m : RAM) (body : List Byte) :=
  ∀ {w a p}, Context domain mode v w → Call domain mode v m w a →
    Input domain mode v m body → Parsed v w a body → v 11 ≠ 0 → Packet body (v 14) p →
    Storage domain mode v m →
    Space domain v w (output mode v w p) (dataPtr v p) (pack p.payload) →
    RunsCompressed domain v w (output mode v w p) (dataPtr v p) (pack p.payload)
      (Entropy domain (base w+96) (v 10)) (seedBytes v m) a

variable {domain : Nat → Prop} {s : Cpu} {m a z : RAM} {mode : Mode}
  {v w t u : Registers} {fuel pc : Nat} {body : List Byte}
variable {p : Zstd.Prefix} {frame work : Nat} {o : Output}
  {prior : Zstd.SeqState} {tree : Option Zstd.Huffman}

theorem Entropy.ofCaller (state : u 10 = frame)
    (ptr : readLE m 8 (u 10) = work) (rom : Link.Rodata domain dataAddress rodata m)
    (treeState : Coded.Previous domain u m work tree)
    (installed : Tables.Prior u work m prior) (valid : prior.Valid)
    (positive : 0 < prior.recent.first)
    (recent : Block.RecentAt domain m (u 10) prior.recent.first prior.recent.second
      prior.recent.third) :
    Entropy domain frame work m tree prior := by
  subst frame
  refine ⟨ptr,rom,?_,?_,valid,positive,recent⟩
  · intro t eq
    cases tree <;> simp only [Coded.Previous,eq] <;> exact treeState
  intro t eq
  have move {index table} (row : Block.Installed u work m index table) :
      Block.Installed t work m index table := by
    refine ⟨row.rows,?_,row.limit⟩
    rw [Block.tableLog,eq]
    exact row.log
  unfold Tables.Prior at installed ⊢
  cases h : prior.tables <;> rw [h] at installed
  case none => rw [eq]; exact installed
  case some =>
    exact ⟨by rw [eq]; exact installed.1,move installed.2.1,move installed.2.2.1,
      move installed.2.2.2⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged
