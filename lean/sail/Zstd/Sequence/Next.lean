import Zstd.Sequence.Request
import Zstd.Sequence.Transition

/-! Rejoin final sequences and both FSE update paths at the offset
    calculation. The final sequence consumes no transition bits. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc literals x y mb lb : Nat} {q : SequenceStart} {l o d : Zstd.Entry}

namespace Block

def afterFields (q : SequenceStart) (o : Zstd.Entry) (x y : Nat) :=
  q.left-(o.symbol+x+y)

def commandLeft (q : SequenceStart) (l o d : Zstd.Entry) (x y : Nat) :=
  if q.count = 1 then afterFields q o x y
  else afterFields q o x y-(l.bits+d.bits+o.bits)

def commandRAM (u : Registers) (a : RAM) (q : SequenceStart) (l o d : Zstd.Entry) (x y : Nat) :=
  if q.count = 1 then a else nextRAM a (sp u) q.input (afterFields q o x y) l o d

end Block

def SequenceStart.truncated (q : SequenceStart) (l o d : Zstd.Entry) (x y : Nat) : Prop :=
  q.count ≠ 1 ∧ Block.afterFields q o x y < l.bits+d.bits+o.bits

def DirectTransition (domain : Nat → Prop) (v : Registers) (m : RAM) (literals : Nat)
    (q : SequenceStart) (l o d : Zstd.Entry) (x y mb lb : Nat) (s : Cpu) : Prop :=
  ∃ w u t a n r z b j, DirectFirst domain v m w u t a ∧
    Block.Region domain u (frameRAM v a) (v 10) ∧
    Block.literalCount u (frameRAM v a) = literals ∧
    Block.TablesReady u (frameRAM v a) (v 10) r z q.tables q.input ∧
    Block.StartInput domain u r z ∧ Block.startExit u z = 825 ∧ q.Bounds ∧
    Block.ExtraReady u b (v 10) (v 14-literals) literals q o.symbol x y mb lb ∧
    Block.TransitionKept b j ∧ j 31 = Block.commandLeft q l o d x y ∧
    Link.AtPC text domain s n (ZstdPC.block+1144) j
      (Block.commandRAM u (Block.loopRAM u r z q) q l o d x y)

open Classical in
theorem DirectRequest.transition
    (req : DirectRequest domain v m literals q o.symbol x y mb lb s)
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 10)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.bits ≤ 9) (ofs : o.bits ≤ 9) (mat : d.bits ≤ 9)
    (mx : x ≤ 16) (ly : y ≤ 16)
    (good : ¬q.badRequest o.symbol x y mb lb literals (v 14-literals)) :
    if q.truncated l o d x y then DirectFailure domain v pc s
    else DirectTransition domain v m literals q l o d x y mb lb s := by
  obtain ⟨w,u,t,a,n,r,z,b,ctx,region,num,ready,input,ok,bounds,extra,hit⟩ := req
  unfold SequenceStart.truncated
  by_cases last : q.count = 1
  · rw [if_pos last] at hit
    rw [if_neg (fun bad => bad.1 last)]
    refine ⟨w,u,t,a,n,r,z,b,b,ctx,region,num,ready,input,ok,bounds,extra,fun _ _ => rfl,?_,?_⟩
    · rw [Block.commandLeft,if_pos last]; exact extra.bits
    rw [Block.commandRAM,if_pos last]
    exact hit
  rw [if_neg last] at hit
  have size : q.input.size ≤ 131072 := by rw [← ready.cursor.len]; exact input.size
  unfold SequenceStart.badRequest at good
  have run := extra.transition region (ready.initialSlots region ok bounds) bounds size ll off ml
    lit ofs mat (by omega) mx ly (by omega) hit
  dsimp only at run
  unfold Block.afterFields
  split
  · next short =>
    rw [if_pos short.2] at run
    obtain ⟨j,fixed,fail⟩ := run
    exact ctx.unwind h link fixed (ctx.loopReturn h above ready.stable) fail
  next enough =>
    rw [if_neg (fun bad => enough ⟨last,bad⟩)] at run
    obtain ⟨k,j,keep,bits,path⟩ := run
    refine ⟨w,u,t,a,k,r,z,b,j,ctx,region,num,ready,input,ok,bounds,extra,keep,?_,?_⟩
    · rw [Block.commandLeft,if_neg last]; exact bits
    rw [Block.commandRAM,if_neg last]
    exact path

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
