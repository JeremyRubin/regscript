import Zstd.Sequence.ExtraLengths

/-! Both length checks precede the count update. Only a nonfinal
    sequence reaches the state-transition reads. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {domain : Nat → Prop} {s : Cpu} {u v w : Registers} {m a : RAM}
  {q : SequenceStart} {work room n fuel x y mb lb : Nat} {l o d : Zstd.Entry}

structure ExtraReady (u r : Registers) (work room n : Nat) (q : SequenceStart)
    (off x y mb lb : Nat) : Prop extends Fixed u r where
  frame : r 18 = u 10
  out : r 8 = u 13
  base : r 9 = work
  page : r 20 = 4096
  width : r 25 = 64
  space : r 27 = room
  available : r 24 = n
  literal : r 22 = literalSize q off x y lb
  matchLen : r 21 = matchSize q off x mb
  count : r 26 = q.count-1
  bits : r 31 = q.left-(off+x+y)
  used : r 7 = off+x+y
  llWidth : r 6 = y
  offset : r 10 = off
  llRow : r 15 = work+4*q.ll
  ofRow : r 12 = work+2048+4*q.off
  mlRow : r 14 = work+3072+4*q.ml
  shift : r 19 = 63
  aligned : r 13 = window q.input q.left 0
  afterML : r 28 = window q.input q.left (off+x)

private theorem LoopRegs.fixedExtra {t : Registers} (regs : LoopRegs u v work room q)
    (keep : ∀ i, i ∉ [5,6,7,10,11,12,13,14,15,16,17,19,21,22,24,26,28,29,30,31] →
      t i = v i) : Fixed u t := by
  refine ⟨(keep 2 (by decide)).trans regs.stack,?_⟩
  intro i quiet other free
  have same := regs.kept i quiet other free
  simp [volatile] at quiet
  simp [slots] at free
  rw [keep i (by simp; omega),same]

theorem WidthsReady.extras (fields : WidthsReady u v w work a q l o d)
    (regs : LoopRegs u v work room q) (region : Region domain u m work)
    (slots : StateSlots u work a q.input q.tables q.ll q.off q.ml)
    (rom : Link.Rodata domain dataAddress rodata a) (bounds : q.Bounds)
    (pos : q.left < 2^31) (lit : l.symbol < 36) (mat : d.symbol < 53)
    (ml : w 17 = x) (ll : w 6 = y) (enough : o.symbol+x+y ≤ q.left)
    (size : n < 2^31) (count : readLE a 4 (sp u+108) = n)
    (llBase : Zstd.Wire.llBase[l.symbol]? = some lb)
    (mlBase : Zstd.Wire.mlBase[d.symbol]? = some mb)
    (live : 0 < q.count) (small : q.count < 2^31)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1032) w a) :
    if n < literalSize q o.symbol x y lb then
      ∃ t, Fixed u t ∧ Link.AtPC text domain s (fuel+16) (ZstdPC.block+502) t a
    else if room < matchSize q o.symbol x mb then
      ∃ t, Fixed u t ∧ t 11 = 0 ∧ Link.AtPC text domain s (fuel+16+11) (ZstdPC.block+503) t a
    else
      ∃ t, ExtraReady u t work room n q o.symbol x y mb lb ∧
        Link.AtPC text domain s (fuel+16+11+3) (if q.count = 1 then ZstdPC.block+1144 else ZstdPC.block+1062) t a := by
  have used := fields.used
  rw [ml,ll] at used
  obtain ⟨aligned,shifted,retained,num,len,path⟩ := fields.literal regs region slots rom bounds
    pos lit ml ll (by omega) size count llBase hit
  let g := literalRegs rv w n lb
  obtain ⟨_,_,_,_,_,gKeep⟩ := literalRegs.values rv w n lb
  have kept (i : Nat) (outside : i ∉ [5,6,7,10,11,12,13,14,15,16,17,19,22,24,28,29,30]) :
      g i = v i := by
    simp at outside
    exact (gKeep i (by simp; omega)).trans (fields.kept i (by simp; omega))
  split
  · next bad =>
    rw [if_pos bad] at path
    exact ⟨g,regs.fixedExtra (fun i free => kept i (by simp at free; simp; omega)),path⟩
  next good =>
    rw [if_neg good] at path
    have := fields.mlWidth
    have := fields.total
    obtain ⟨mlen,zero,result⟩ := matchLength rom mat ((gKeep 16 (by decide)).trans fields.matchLen)
      mlBase shifted ((gKeep 17 (by decide)).trans ml) (by omega) (by omega) (by omega)
      ((kept 27 (by decide)).trans regs.space) path
    let j := matchRegs rv g mb
    obtain ⟨_,_,keepM⟩ := matchRegs.values rv g mb
    have keepJ (i : Nat) (outside : i ∉ [5,6,7,10,11,12,13,14,15,16,17,19,21,22,24,28,29,30]) :
        j i = v i := by
      simp at outside
      exact (keepM i (by simp; omega)).trans (kept i (by simp; omega))
    split
    · next bad =>
      rw [if_pos bad] at result
      exact ⟨j,regs.fixedExtra (fun i free => keepJ i (by simp at free; simp; omega)),zero,result⟩
    next fits =>
      rw [if_neg fits] at result
      have nc := (keepJ 26 (by decide)).trans regs.count
      have left := (keepJ 31 (by decide)).trans regs.bits
      have before (i : Nat) (outside : i ∉ [5,11,13,16,17,21,22,24,28,29,30]) :
          j i = w i := by
        simp at outside
        exact (keepM i (by simp; omega)).trans (gKeep i (by simp; omega))
      have cost := (before 7 (by decide)).trans used
      obtain ⟨remaining,bits,done⟩ := zstd_sequence_extra.next verifier_image (w := j) result
        (by omega) (by omega) (by omega) (by omega)
      rw [nc] at remaining done
      rw [left,cost] at bits
      obtain ⟨_,_,update⟩ := extraUpdate.values rv j
      have fromRow (i : Nat) (outside : i ∉ [5,11,13,16,17,21,22,24,26,28,29,30,31]) :
          extraUpdate rv j i = w i := by
        simp at outside
        exact (update i (by omega) (by omega)).trans (before i (by simp; omega))
      have keep (i : Nat) (outside : i ∉ [5,6,7,10,11,12,13,14,15,16,17,19,21,22,24,26,28,29,30,31]) :
          extraUpdate rv j i = v i := by
        simp at outside
        exact (fromRow i (by simp; omega)).trans (fields.kept i (by simp; omega))
      refine ⟨_,⟨regs.fixedExtra keep,?_,?_,?_,?_,?_,?_,?_,?_,?_,remaining,bits,?_,?_,?_,?_,?_,?_,
        ?_,?_,?_⟩,done⟩
      · exact (keep 18 (by decide)).trans regs.frame
      · exact (keep 8 (by decide)).trans regs.out
      · exact (keep 9 (by decide)).trans regs.base
      · exact (keep 20 (by decide)).trans regs.page
      · exact (keep 25 (by decide)).trans regs.width
      · exact (keep 27 (by decide)).trans regs.space
      · exact (update 24 (by decide) (by decide)).trans ((keepM 24 (by decide)).trans num)
      · exact (update 22 (by decide) (by decide)).trans ((keepM 22 (by decide)).trans len)
      · exact (update 21 (by decide) (by decide)).trans mlen
      · exact (fromRow 7 (by decide)).trans used
      · exact (fromRow 6 (by decide)).trans ll
      · exact (fromRow 10 (by decide)).trans fields.offset
      · exact (fromRow 15 (by decide)).trans fields.llRow
      · exact (fromRow 12 (by decide)).trans fields.ofRow
      · exact (fromRow 14 (by decide)).trans fields.mlRow
      · exact (fromRow 19 (by decide)).trans fields.shift
      · exact (update 13 (by decide) (by decide)).trans ((keepM 13 (by decide)).trans aligned)
      · exact (update 28 (by decide) (by decide)).trans ((keepM 28 (by decide)).trans retained)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
