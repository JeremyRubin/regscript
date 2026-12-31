import Zstd.Sequence.IterDistanceSlots

/-! At a later sequence the just-decoded distance can refer to bytes
    emitted by earlier commands as well as to the pending literals.
    The zero and too-far cases both return through the checked frames. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {domain : Nat → Prop} {s : Cpu} {v w u b j : Registers} {m a initial z : RAM}
  {q : SequenceStart} {hist : Nat × Nat × Nat} {l o d : Zstd.Entry}
  {pc k n room pos src tag x y mb lb spill : Nat}

theorem LoopFrame.iterDistance (ctx : LoopFrame domain v m w u a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (region : Block.Region domain u initial (v 10))
    (mem : RestartSlots domain v u (frameRAM v a) z q hist src tag n pos spill)
    (bounds : q.Bounds) (size : q.input.size ≤ 131072)
    (fit : pos+n+room ≤ v 14) (positive : 0 < hist.1)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.bits ≤ 9) (ofs : o.bits ≤ 9) (mat : d.bits ≤ 9)
    (good : ¬q.badRequest o.symbol x y mb lb n room)
    (extra : Block.ExtraReady u b (v 10) room n q o.symbol x y mb lb)
    (keep : Block.TransitionKept b j) (bits : j 31 = Block.commandLeft q l o d x y)
    (hit : Link.AtPC text domain s k (ZstdPC.block+1144) j (Block.commandRAM u z q l o d x y)) :
    let cmd := Block.iterCommand q hist l o d x y mb lb
    if cmd.distance = 0 ∨ pos+cmd.literals < cmd.distance then DirectFailure domain v pc s
    else ∃ fuel r A, Block.CopyRegs u r (v 10) room n (q.count-1) cmd pos ∧
      RestartSlots domain v u (frameRAM v a) A (cmd.next q) cmd.history src tag n pos ∧
      Block.CommandKept v u z A ∧ Link.AtPC text domain s fuel (ZstdPC.block+1214) r A := by
  intro cmd
  unfold SequenceStart.badRequest at good
  obtain ⟨k',g,A,record,found⟩ := extra.resolve keep bits (mem.historySlots region) positive
    (by omega) (by omega) hit
  obtain ⟨updated,away⟩ := mem.afterResolve (mb := mb) ctx h region bounds size ll off ml lit ofs mat record
  have dst := (record.same 8 (by decide)).trans extra.out
  have len : g 22 = cmd.literals := (record.same 22 (by decide)).trans extra.literal
  have val : g 23 = cmd.distance := record.distance
  have small : pos+g 22 < 2^31 := by
    have := h.small
    rw [len]
    change pos+Block.literalSize q o.symbol x y lb < 2^31
    omega
  obtain ⟨p,used,avail,direct,_,same,path⟩ := Block.zstdDistance found
    (by rw [dst]; have := updated.out.fits; omega)
    (by rw [dst]; exact fun i lo hi => updated.out.mapped i lo (by omega))
    (by rw [dst]; exact updated.out.tape) (pos := pos) (by rw [dst]; exact updated.out.position)
    small (by rw [record.distance]; exact record.history.low)
  rw [len,val] at path
  have fixed := record.toFixed.keep (u := p) (by
    intro i quiet
    simp [volatile] at quiet
    exact same i (by simp; omega))
  split
  · next reject =>
    rw [if_pos reject] at path
    exact ctx.unwind h link fixed updated.saved path
  next accepted =>
    rw [if_neg accepted] at path
    rw [len] at avail
    have hold (i : Nat) (free : i ∉ [1,5,6,7,10,11,12,13,14,15,16,17,19,23,28,29,30,31]) :
        p i = b i := by
      refine (same i ?_).trans (record.same i free)
      simp at free
      simp
      omega
    refine ⟨_,p,A,?_,updated,away,path⟩
    exact ⟨fixed,(hold 18 (by decide)).trans extra.frame,(hold 8 (by decide)).trans extra.out,
      (hold 9 (by decide)).trans extra.base,(hold 20 (by decide)).trans extra.page,
      (hold 25 (by decide)).trans extra.width,(hold 27 (by decide)).trans extra.space,
      (hold 24 (by decide)).trans extra.available,(hold 22 (by decide)).trans extra.literal,
      (hold 21 (by decide)).trans extra.matchLen,(hold 26 (by decide)).trans extra.count,
      (same 23 (by decide)).trans val,used,avail,direct⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
