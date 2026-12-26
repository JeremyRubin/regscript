import Zstd.Sequence.Resolved
import Zstd.Sequence.CopyState
import Zstd.Sequence.Distance
import Zstd.Sequence.CommandSlots

/-! Select the first copy only after the resident history check. A
    zero distance or a distance beyond the pending literal run must
    unwind both frames before the first output write. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc literals x y mb lb : Nat} {q : SequenceStart} {l o d : Zstd.Entry}

namespace Block

def iterCommand (q : SequenceStart) (hist : Nat × Nat × Nat) (l o d : Zstd.Entry)
    (x y mb lb : Nat) : CommandView :=
  let recent := commandHistory q o.symbol x y lb hist
  ⟨nextLL q l o x y,nextOff q l o d x y,nextML q l o d x y,commandLeft q l o d x y,
    recent,literalSize q o.symbol x y lb,matchSize q o.symbol x mb,recent.1⟩

def commandView (q : SequenceStart) (l o d : Zstd.Entry) (x y mb lb : Nat) : CommandView :=
  iterCommand q (1,4,8) l o d x y mb lb

end Block

theorem DirectTransition.distance
    (res : DirectTransition domain v m literals q l o d x y mb lb s)
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 10)
    (fit : literals ≤ v 14) (minimum : 3 ≤ mb)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.bits ≤ 9) (ofs : o.bits ≤ 9) (mat : d.bits ≤ 9)
    (good : ¬q.badRequest o.symbol x y mb lb literals (v 14-literals)) :
    let cmd := Block.commandView q l o d x y mb lb
    if cmd.distance = 0 ∨ cmd.literals < cmd.distance then DirectFailure domain v pc s
    else DirectCopy domain v m literals q cmd s := by
  intro cmd
  obtain ⟨w,u,t,a,n,r,z,b,j,ctx,region,num,ready,input,ok,bounds,extra,keep,bits,hit⟩ := res
  have init := ready.historySlots ctx region ok bounds
  unfold SequenceStart.badRequest at good
  obtain ⟨k,g,A,record,found⟩ := extra.resolve keep bits init (by decide) (by omega) (by omega) hit
  obtain ⟨saved,desc⟩ := ctx.outputSlots h above ready.stable record.outside
  have dst := (record.same 8 (by decide)).trans extra.out
  have len : g 22 = cmd.literals := (record.same 22 (by decide)).trans extra.literal
  have val : g 23 = cmd.distance := record.distance
  have small : g 22 < 2^31 := by
    have := h.small
    rw [len]
    change Block.literalSize q o.symbol x y lb < 2^31
    omega
  obtain ⟨p,pos,avail,direct,_,same,path⟩ := Block.zstdDistance found
    (by rw [dst]; have := desc.fits; omega)
    (by rw [dst]; exact desc.mapped) (by rw [dst]; exact desc.tape)
    (pos := 0) (by rw [dst]; exact desc.position) (by omega)
    (by rw [record.distance]; exact record.history.low)
  rw [Nat.zero_add,len,val] at path
  have fixed := record.toFixed.keep (u := p) (by
    intro i quiet
    simp [volatile] at quiet
    exact same i (by simp; omega))
  split
  · next reject =>
    rw [if_pos reject] at path
    exact ctx.unwind h link fixed saved path
  next accepted =>
    rw [if_neg accepted] at path
    have slots := ready.initialSlots region ok bounds
    have idx := slots.commandIndices (x := x) (y := y) region bounds ll off ml lit ofs mat
    have low : Block.commandLeft q l o d x y < 2^64 := by
      have size : q.input.size ≤ 131072 := by rw [← ready.cursor.len]; exact input.size
      have := bounds.remaining
      unfold Block.commandLeft Block.afterFields
      split <;> omega
    obtain ⟨indices,left⟩ := idx.afterHistory init.apart low record.outside
    have state := slots.afterHistory region indices record.outside
    obtain ⟨src,tag,count⟩ := ready.commandLiteralFields region record.outside
    rw [len] at avail
    have hold (i : Nat) (free : i ∉ [1,5,6,7,10,11,12,13,14,15,16,17,19,23,28,29,30,31]) :
        p i = b i := by
      refine (same i ?_).trans (record.same i free)
      simp at free
      simp
      omega
    have valid : Block.CopyBounds literals (v 14) cmd := by
      refine ⟨fit,?_,?_,?_,by omega,by omega⟩
      · change Block.literalSize q o.symbol x y lb ≤ literals
        omega
      · change 3 ≤ Block.matchSize q o.symbol x mb
        unfold Block.matchSize
        omega
      change Block.matchSize q o.symbol x mb ≤ v 14-literals
      omega
    refine ⟨w,u,t,a,_,p,A,ctx,region,num,valid,?_,
      ⟨saved,desc,state,record.history,left,src,tag,count.trans num,
        ready.commandInput region record.outside,ready.commandROM region record.outside⟩,path⟩
    exact ⟨fixed,(hold 18 (by decide)).trans extra.frame,(hold 8 (by decide)).trans extra.out,
      (hold 9 (by decide)).trans extra.base,(hold 20 (by decide)).trans extra.page,
      (hold 25 (by decide)).trans extra.width,(hold 27 (by decide)).trans extra.space,
      (hold 24 (by decide)).trans extra.available,(hold 22 (by decide)).trans extra.literal,
      (hold 21 (by decide)).trans extra.matchLen,(hold 26 (by decide)).trans extra.count,
      (same 23 (by decide)).trans val,pos,avail,direct⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
