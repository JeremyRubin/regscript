import Zstd.Sequence.Amounts
import Zstd.Sequence.TransitionBudget
import Zstd.Sequence.TransitionWindow
import Zstd.Sequence.TransitionRows

/-! The fields arrive in literal, match, offset order on the wire.
    The register and table order is literal, offset, match. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {domain : Nat → Prop} {s : Cpu} {u w : Registers} {m a : RAM}
  {q : SequenceStart} {work room n fuel x y mb lb : Nat} {l o d : Zstd.Entry}

def nextRAM (a : RAM) (stack : Nat) (input : ByteArray) (left : Nat) (l o d : Zstd.Entry) :=
  let ll := l.base + Zstd.bitRead input (left-l.bits) l.bits
  let ml := d.base + Zstd.bitRead input (left-(l.bits+d.bits)) d.bits
  let off := o.base + Zstd.bitRead input (left-(l.bits+d.bits+o.bits)) o.bits
  transitionRAM a stack ll off ml

def TransitionKept (w r : Registers) : Prop :=
  ∀ i, i ∉ [1,5,6,7,11,12,14,15,16,17,19,23,28,29,30,31] → r i = w i

theorem Fixed.transition {r : Registers} (fixed : Fixed u w)
    (keep : TransitionKept w r) : Fixed u r := by
  refine ⟨(keep 2 (by decide)).trans fixed.stack,?_⟩
  intro i quiet other free
  have same := fixed.kept i quiet other free
  simp [volatile] at quiet
  simp [slots] at free
  rw [keep i (by simp; omega),same]

theorem ExtraReady.transition (extra : ExtraReady u w work room n q o.symbol x y mb lb)
    (region : Region domain u m work)
    (st : StateSlots u work a q.input q.tables q.ll q.off q.ml)
    (bounds : q.Bounds) (size : q.input.size ≤ 131072)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.bits ≤ 9) (ofs : o.bits ≤ 9) (mat : d.bits ≤ 9)
    (allowed : o.symbol ≤ 17) (mx : x ≤ 16) (ly : y ≤ 16)
    (available : o.symbol+x+y ≤ q.left)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1062) w a) :
    let left := q.left-(o.symbol+x+y)
    if left < l.bits+d.bits+o.bits then
      ∃ r, Fixed u r ∧ Link.AtPC text domain s (fuel+6) (ZstdPC.block+502) r a
    else
      ∃ k r, TransitionKept w r ∧ r 31 = left-(l.bits+d.bits+o.bits) ∧
        Link.AtPC text domain s k (ZstdPC.block+1144) r (nextRAM a (sp u) q.input left l o d) := by
  intro left
  obtain ⟨lr,orr,dr⟩ := st.transitionRows region bounds ll off ml lit ofs mat
  rw [← extra.llRow] at lr
  rw [← extra.ofRow] at orr
  rw [← extra.mlRow] at dr
  have pos : w 31 = left := extra.bits
  have := bounds.remaining
  have cost := extra.used
  have low : w 31 < 2^31 := by unfold left at pos; omega
  obtain ⟨b,llBits,sum,mlBits,offBits,same,branch⟩ :=
    zstdTransitionBudget hit lr.fits lr.byte lr.bits orr.fits orr.byte orr.bits dr.fits
      dr.byte dr.bits lit ofs mat (by omega) low
  split
  · next short =>
    rw [if_pos (by omega)] at branch
    exact ⟨b,extra.toFixed.transition (by
      intro i free
      simp at free
      exact same i (by simp; omega)),branch.2.2.2⟩
  next enough =>
    rw [if_neg (by omega)] at branch
    obtain ⟨cur,total,_,path⟩ := branch
    rw [← total] at path
    rw [cost] at total
    have stack := (same 2 (by decide)).trans extra.stack
    have limit : o.symbol+x+y+(l.bits+o.bits+d.bits) ≤ q.left := by unfold left at enough; omega
    obtain ⟨k,t,start,used,word,cursor,rest,fits,valid,kept,aligned⟩ :=
      zstdTransitionWindow path total (cur.trans extra.bits) ((same 28 (by decide)).trans extra.afterML)
        ((same 6 (by decide)).trans extra.llWidth) ((same 19 (by decide)).trans extra.shift)
        stack region st bounds size ly (by omega) limit
    have keep (i : Nat) (free : i ∉ [1,5,6,7,11,16,17,19,23,28,29,30,31]) : t i = w i := by
      simp at free
      exact (kept i (by simp; omega)).trans (same i (by simp; omega))
    rw [← keep 15 (by decide)] at lr
    rw [← keep 12 (by decide)] at orr
    rw [← keep 14 (by decide)] at dr
    have stk := (kept 2 (by decide)).trans stack
    have leftEq := rest.trans (cur.trans pos)
    have := region.input.top
    have := region.input.fits 2
    have := lr.fits
    have := orr.fits
    have := dr.fits
    obtain ⟨j,_,_,_,remain,hold,done⟩ := zstdTransitionFields aligned (by omega)
      (by omega) lr.half lr.base (by omega) orr.half orr.base (by omega) dr.half dr.base
      word cursor (by omega) ((kept 11 (by decide)).trans sum) ((kept 5 (by decide)).trans llBits)
      ((kept 17 (by decide)).trans offBits) ((kept 16 (by decide)).trans mlBits) (by omega) (by omega)
    rw [leftEq] at remain done
    rw [stk] at done
    refine ⟨_,j,?_,remain,done⟩
    intro i free
    simp at free
    exact (hold i (by simp; omega)).trans (keep i (by simp; omega))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
