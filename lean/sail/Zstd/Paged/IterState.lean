import Zstd.Paged.TablesWire
import Zstd.Sequence.Iterate
import Zstd.Sequence.IterDistanceSlots
import Zstd.Sequence.CopyMatchState

/-! Command operands are independent of the output buffer. Only the
    register holding the destination record is needed before selecting
    the current-page or multi-page copy. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Iter

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 700000


open Verifier Block

def next (stream : Zstd.SeqStream) (cmd : Zstd.Command) : Zstd.SeqStream :=
  ⟨stream.input,stream.tables,cmd.states,cmd.left,stream.count-1⟩

def view (cmd : Zstd.Command) : CommandView :=
  ⟨cmd.states.ll,cmd.states.of,cmd.states.ml,cmd.left,
    (cmd.recent.first,cmd.recent.second,cmd.recent.third),
    cmd.step.literals,cmd.step.length,cmd.step.distance⟩

def distances (recent : Zstd.Recent) := (recent.first,recent.second,recent.third)

structure Slots (domain : Nat → Prop) (u : Registers) (work : Nat) (z : RAM)
    (q : SequenceStart) (recent : Zstd.Recent) (n : Nat) : Prop where
  state : StateSlots u work z q.input q.tables q.ll q.off q.ml
  history : RecentAt domain z (u 10) recent.first recent.second recent.third
  remaining : readLE z 4 (sp u+108) = n
  rom : Link.Rodata domain dataAddress rodata z

def Kept (u : Registers) (before after : RAM) :=
  ∀ i, (i < sp u+40 ∨ sp u+48 ≤ i) → (i < sp u+64 ∨ sp u+88 ≤ i) →
    (i < u 10+24 ∨ u 10+36 ≤ i) → after i = before i

structure After (u r : Registers) (work room count : Nat) (cmd : Zstd.Command) : Prop
    extends Fixed u r where
  frame : r 18 = u 10
  out : r 8 = u 13
  base : r 9 = work
  page : r 20 = 4096
  width : r 25 = 64
  space : r 27 = room
  literal : r 22 = cmd.step.literals
  matchLen : r 21 = cmd.step.length
  count : r 26 = count

structure Regs (u r : Registers) (work room n count : Nat) (cmd : Zstd.Command) : Prop
    extends After u r work room count cmd where
  available : r 24 = n
  distance : r 23 = cmd.step.distance

variable {domain : Nat → Prop} {u r t : Registers} {work room n count : Nat}
  {cmd : Zstd.Command}

theorem Regs.keep (regs : Regs u r work room n count cmd) (same : CopyMatch.Held r t) :
    After u t work room count cmd := by
  refine ⟨⟨(same 2 (by decide) rfl (by decide)).trans regs.stack,?_⟩,
    (same 18 (by decide) rfl (by decide)).trans regs.frame,
    (same 8 (by decide) rfl (by decide)).trans regs.out,
    (same 9 (by decide) rfl (by decide)).trans regs.base,
    (same 20 (by decide) rfl (by decide)).trans regs.page,
    (same 25 (by decide) rfl (by decide)).trans regs.width,
    (same 27 (by decide) rfl (by decide)).trans regs.space,
    (same 22 (by decide) rfl (by decide)).trans regs.literal,
    (same 21 (by decide) rfl (by decide)).trans regs.matchLen,
    (same 26 (by decide) rfl (by decide)).trans regs.count⟩
  intro i quiet ne free
  refine Eq.trans ?_ (regs.kept i quiet ne free)
  simp [Block.slots] at free
  exact same i (by omega) quiet (by simp; omega)

theorem Regs.restore (regs : Regs u r work room n count cmd) (same : Restores r t) :
    Regs u t work room n count cmd :=
  ⟨regs.keep (fun i link quiet _ => same i link quiet),
    (same 24 (by decide) rfl).trans regs.available,
    (same 23 (by decide) rfl).trans regs.distance⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Iter
