import Zstd.Sequence.RestartSlots
import Zstd.Sequence.Next

/-! One pass from the sequence loop head to offset resolution. A
    previous match may have consumed the space needed by later ones.
    The remaining count only bounds the machine decrement. Each new
    request checks its own two lengths against the current budgets. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {domain : Nat → Prop} {s : Cpu} {v w u b : Registers} {m a initial z : RAM}
  {pc fuel room src tag n pos x y mb lb spill : Nat} {q : SequenceStart}
  {hist : Nat × Nat × Nat} {l o d : Zstd.Entry}

def Block.IterationFailure (domain : Nat → Prop) (u : Registers) (z : RAM) (s : Cpu) :=
  ∃ k r, Block.Fixed u r ∧ (Link.AtPC text domain s k (ZstdPC.block+502) r z ∨
    r 11 = 0 ∧ Link.AtPC text domain s k (ZstdPC.block+503) r z)

open Classical in
theorem Block.iterate {work : Nat} (hit : Link.AtPC text domain s fuel (ZstdPC.block+958) b z)
    (region : Block.Region domain u initial work)
    (regs : Block.LoopRegs u b work room q)
    (st : Block.StateSlots u work z q.input q.tables q.ll q.off q.ml)
    (rom : Link.Rodata domain dataAddress rodata z)
    (remaining : readLE z 4 (Block.sp u+108) = n)
    (bounds : q.Bounds) (size : q.input.size ≤ 131072)
    (live : 0 < q.count) (count : q.count ≤ 131072) (fit : n+room ≤ 131072)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.symbol < 36) (mat : d.symbol < 53)
    (mx : Zstd.Wire.mlBits[d.symbol]? = some x) (ly : Zstd.Wire.llBits[l.symbol]? = some y)
    (mBase : Zstd.Wire.mlBase[d.symbol]? = some mb) (lBase : Zstd.Wire.llBase[l.symbol]? = some lb)
    (llBits : l.bits ≤ 9) (ofBits : o.bits ≤ 9) (mlBits : d.bits ≤ 9) :
    if q.badRequest o.symbol x y mb lb n room ∨ q.truncated l o d x y then
      Block.IterationFailure domain u z s
    else
      ∃ k r j, Block.ExtraReady u r work room n q o.symbol x y mb lb ∧
        Block.TransitionKept r j ∧ j 31 = Block.commandLeft q l o d x y ∧
        Link.AtPC text domain s k (ZstdPC.block+1144) j (Block.commandRAM u z q l o d x y) := by
  unfold SequenceStart.badRequest SequenceStart.truncated
  by_cases bad : 17 < o.symbol
  · rw [if_pos (.inl (.inl bad))]
    obtain ⟨e,r,found,_,_,same,done⟩ := regs.offset region st bounds hit
    obtain rfl := Option.some.inj (found.symm.trans off)
    rw [if_pos bad] at done
    have keep : Preserved b r := by
      intro i quiet
      simp [volatile] at quiet
      exact same i (by simp; omega)
    exact ⟨_,r,regs.toFixed.keep keep,.inl done⟩
  have allowed := Nat.le_of_not_lt bad
  obtain ⟨c,rows,loaded⟩ := regs.fetch region st bounds size ll off ml allowed hit
  obtain ⟨p,fields,done⟩ := rows.widths regs rom lit mat allowed loaded
  have xx := Option.some.inj (fields.ml.symm.trans mx)
  have yy := Option.some.inj (fields.ll.symm.trans ly)
  have used := fields.used
  rw [xx,yy] at used
  by_cases short : q.left < o.symbol+x+y
  · rw [if_pos (.inl (.inr (.inl short)))]
    rw [if_pos (by omega)] at done
    have fixed : Block.Fixed u p := by
      refine ⟨(fields.kept 2 (by decide)).trans regs.stack,?_⟩
      intro i quiet other free
      have same := regs.kept i quiet other free
      simp [volatile] at quiet
      simp [Block.slots] at free
      rw [fields.kept i (by simp; omega),same]
    exact ⟨_,p,fixed,.inl done⟩
  rw [if_neg (by omega)] at done
  have := bounds.remaining
  have path := fields.extras regs region st rom bounds (by omega) lit mat
    xx yy (by omega) (by omega) remaining lBase mBase live (by omega) done
  by_cases large : n < Block.literalSize q o.symbol x y lb
  · rw [if_pos (.inl (.inr (.inr (.inl large))))]
    rw [if_pos large] at path
    obtain ⟨j,fixed,fail⟩ := path
    exact ⟨_,j,fixed,.inl fail⟩
  rw [if_neg large] at path
  by_cases over : room < Block.matchSize q o.symbol x mb
  · rw [if_pos (.inl (.inr (.inr (.inr over))))]
    rw [if_pos over] at path
    obtain ⟨j,fixed,zero,fail⟩ := path
    exact ⟨_,j,fixed,.inr ⟨zero,fail⟩⟩
  rw [if_neg over] at path
  obtain ⟨r,extra,run⟩ := path
  by_cases last : q.count = 1
  · rw [if_pos last] at run
    rw [if_neg (by omega)]
    rw [Block.commandLeft,if_pos last,Block.commandRAM,if_pos last]
    exact ⟨_,r,r,extra,fun _ _ => rfl,extra.bits,run⟩
  rw [if_neg last] at run
  have step := extra.transition region st bounds size ll off ml llBits ofBits mlBits
    allowed (xx ▸ fields.mlWidth) (yy ▸ fields.llWidth) (by omega) run
  dsimp only at step
  unfold Block.afterFields
  by_cases missing : q.left-(o.symbol+x+y) < l.bits+d.bits+o.bits
  · rw [if_pos (.inr ⟨last,missing⟩)]
    rw [if_pos missing] at step
    obtain ⟨j,fixed,fail⟩ := step
    exact ⟨_,j,fixed,.inl fail⟩
  rw [if_neg missing] at step
  rw [if_neg (by omega)]
  obtain ⟨k,j,keep,bits,ready⟩ := step
  refine ⟨k,r,j,extra,keep,?_,?_⟩
  · rw [Block.commandLeft,if_neg last]; exact bits
  rw [Block.commandRAM,if_neg last]
  exact ready

open Classical in
theorem zstdIterate (hit : Link.AtPC text domain s fuel (ZstdPC.block+958) b z)
    (ctx : LoopFrame domain v m w u a) (h : DirectEntry domain v)
    (link : v 1 = address pc) (region : Block.Region domain u initial (v 10))
    (regs : Block.LoopRegs u b (v 10) room q)
    (mem : RestartSlots domain v u (frameRAM v a) z q hist src tag n pos spill)
    (bounds : q.Bounds) (size : q.input.size ≤ 131072)
    (live : 0 < q.count) (count : q.count ≤ 131072) (fit : pos+n+room ≤ v 14)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.symbol < 36) (mat : d.symbol < 53)
    (mx : Zstd.Wire.mlBits[d.symbol]? = some x) (ly : Zstd.Wire.llBits[l.symbol]? = some y)
    (mBase : Zstd.Wire.mlBase[d.symbol]? = some mb) (lBase : Zstd.Wire.llBase[l.symbol]? = some lb)
    (llBits : l.bits ≤ 9) (ofBits : o.bits ≤ 9) (mlBits : d.bits ≤ 9) :
    if q.badRequest o.symbol x y mb lb n room ∨ q.truncated l o d x y then
      DirectFailure domain v pc s
    else
      ∃ k r j, Block.ExtraReady u r (v 10) room n q o.symbol x y mb lb ∧
        Block.TransitionKept r j ∧ j 31 = Block.commandLeft q l o d x y ∧
        Link.AtPC text domain s k (ZstdPC.block+1144) j (Block.commandRAM u z q l o d x y) := by
  have := h.small
  have path := Block.iterate hit region regs mem.state mem.rom mem.remaining bounds size live count
    (by omega) ll off ml lit mat mx ly mBase lBase llBits ofBits mlBits
  split at path
  · rename_i bad
    rw [if_pos bad]
    obtain ⟨_,_,fixed,exit⟩ := path
    rcases exit with fail | ⟨zero,fail⟩
    · exact ctx.unwind h link fixed mem.saved fail
    exact ctx.unwindZero h link fixed mem.saved zero fail
  rw [if_neg (by assumption)]
  exact path

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
