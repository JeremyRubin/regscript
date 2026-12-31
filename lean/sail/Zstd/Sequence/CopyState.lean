import Zstd.Sequence.OutputSlots
import Zstd.Sequence.Indices
import Zstd.Sequence.ResolveHistory

/-! State visible at the first resident copy. Include both the
    selected command and the counters and memory needed to continue
    with another sequence. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

structure CommandView where
  ll : Nat
  off : Nat
  ml : Nat
  left : Nat
  history : Nat × Nat × Nat
  literals : Nat
  length : Nat
  distance : Nat

namespace Block

structure CopyBounds (literals limit : Nat) (cmd : CommandView) : Prop where
  fit : literals ≤ limit
  literal : cmd.literals ≤ literals
  minimum : 3 ≤ cmd.length
  matchLen : cmd.length ≤ limit-literals
  distance : 0 < cmd.distance
  backed : cmd.distance ≤ cmd.literals

structure CopyRegs (u r : Registers) (work room literals count : Nat)
    (cmd : CommandView) (pos : Nat := 0) : Prop extends Fixed u r where
  frame : r 18 = u 10
  out : r 8 = u 13
  base : r 9 = work
  page : r 20 = 4096
  width : r 25 = 64
  space : r 27 = room
  available : r 24 = literals
  literal : r 22 = cmd.literals
  matchLen : r 21 = cmd.length
  count : r 26 = count
  distance : r 23 = cmd.distance
  position : r 10 = pos
  afterLit : r 11 = pos+cmd.literals
  direct : r 12 = 0

structure CopySlots (domain : Nat → Prop) (v u : Registers) (before a : RAM)
    (q : SequenceStart) (literals : Nat) (cmd : CommandView) : Prop where
  saved : ReturnBytes v u before a
  out : OutputSlots domain v u a
  state : StateSlots u (v 10) a q.input q.tables cmd.ll cmd.off cmd.ml
  history : RecentAt domain a (u 10) cmd.history.1 cmd.history.2.1 cmd.history.2.2
  left : readLE a 8 (sp u+40) = cmd.left
  source : readLE a 8 (sp u+96) = u 11+width u before
  tag : readLE a 4 (sp u+104) = kind (byte u before)
  count : readLE a 4 (sp u+108) = literals
  input : ∀ i, i < u 12 → a (u 11 + i) = before (u 11 + i)
  rom : Link.Rodata domain dataAddress rodata a

end Block

def DirectCopy (domain : Nat → Prop) (v : Registers) (m : RAM) (literals : Nat)
    (q : SequenceStart) (cmd : CommandView) (s : Cpu) : Prop :=
  ∃ w u t a n r z, DirectFirst domain v m w u t a ∧
    Block.Region domain u (frameRAM v a) (v 10) ∧
    Block.literalCount u (frameRAM v a) = literals ∧
    Block.CopyBounds literals (v 14) cmd ∧
    Block.CopyRegs u r (v 10) (v 14-literals) literals (q.count-1) cmd ∧
    Block.CopySlots domain v u (frameRAM v a) z q literals cmd ∧
    Link.AtPC text domain s n (ZstdPC.block+1214) r z

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
