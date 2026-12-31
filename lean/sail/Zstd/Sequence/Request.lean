import Zstd.Sequence.Amounts
import Zstd.Sequence.LiteralSlot

/-! Link the offset, bit-count and length guards to public failure.
    A successful request retains the loaded words and all three row
    addresses needed after the last-sequence test. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {pc literals x y mb lb : Nat} {q : SequenceStart} {l o d : Zstd.Entry}

def SequenceStart.badRequest (q : SequenceStart) (off x y mb lb n room : Nat) : Prop :=
  17 < off ∨ q.left < off+x+y ∨
  n < Block.literalSize q off x y lb ∨ room < Block.matchSize q off x mb

def DirectRequest (domain : Nat → Prop) (v : Registers) (m : RAM) (literals : Nat)
    (q : SequenceStart) (off x y mb lb : Nat) (s : Cpu) : Prop :=
  ∃ w u t a n r z b, DirectFirst domain v m w u t a ∧
    Block.Region domain u (frameRAM v a) (v 10) ∧
    Block.literalCount u (frameRAM v a) = literals ∧
    Block.TablesReady u (frameRAM v a) (v 10) r z q.tables q.input ∧
    Block.StartInput domain u r z ∧ Block.startExit u z = 825 ∧ q.Bounds ∧
    Block.ExtraReady u b (v 10) (v 14-literals) literals q off x y mb lb ∧
    Link.AtPC text domain s n (if q.count = 1 then ZstdPC.block+1144 else ZstdPC.block+1062) b
      (Block.loopRAM u r z q)

open Classical in
theorem DirectHeaderResult.request
    (res : DirectHeaderResult domain v m pc literals (some (some q)) s)
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 10)
    (fit : literals ≤ v 14) (live : 0 < q.count) (few : q.count ≤ (v 14-literals)/3)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.symbol < 36) (mat : d.symbol < 53)
    (mx : Zstd.Wire.mlBits[d.symbol]? = some x) (ly : Zstd.Wire.llBits[l.symbol]? = some y)
    (mBase : Zstd.Wire.mlBase[d.symbol]? = some mb) (lBase : Zstd.Wire.llBase[l.symbol]? = some lb) :
    if q.badRequest o.symbol x y mb lb literals (v 14-literals) then DirectFailure domain v pc s
    else DirectRequest domain v m literals q o.symbol x y mb lb s := by
  unfold SequenceStart.badRequest
  by_cases bad : 17 < o.symbol
  · rw [if_pos (.inl bad)]
    exact res.rejectOffset h link above off bad
  have allowed := Nat.le_of_not_lt bad
  by_cases short : q.left < o.symbol+x+y
  · rw [if_pos (.inr (.inl short))]
    exact res.rejectTruncated h link above ll off ml lit mat allowed mx ly short
  obtain ⟨w,u,t,a,n,r,z,b,p,ctx,region,num,ready,input,ok,bounds,regs,fields,done⟩ :=
    res.widths ll off ml lit mat allowed
  have xx := Option.some.inj (fields.ml.symm.trans mx)
  have yy := Option.some.inj (fields.ll.symm.trans ly)
  have used := fields.used
  rw [xx,yy] at used
  have := bounds.remaining
  have limit : q.input.size ≤ 131072 := by rw [← ready.cursor.len]; exact input.size
  have := h.small
  rw [if_neg (by omega)] at done
  have slot := (ready.literalSlot (q := q) region).trans num
  have path := fields.extras regs region (ready.initialSlots region ok bounds)
    (ready.loopROM region) bounds (by omega) lit mat xx yy (by omega)
    (by omega) slot lBase mBase live (by omega) done
  by_cases large : literals < Block.literalSize q o.symbol x y lb
  · rw [if_pos large] at path
    rw [if_pos (.inr (.inr (.inl large)))]
    obtain ⟨j,fixed,fail⟩ := path
    exact ctx.unwind h link fixed (ctx.loopReturn h above ready.stable) fail
  rw [if_neg large] at path
  by_cases over : v 14-literals < Block.matchSize q o.symbol x mb
  · rw [if_pos over] at path
    rw [if_pos (.inr (.inr (.inr over)))]
    obtain ⟨j,fixed,zero,fail⟩ := path
    exact ctx.unwindZero h link fixed (ctx.loopReturn h above ready.stable) zero fail
  rw [if_neg over] at path
  rw [if_neg (by omega)]
  obtain ⟨j,extra,run⟩ := path
  exact ⟨w,u,t,a,_,r,z,j,ctx,region,num,ready,input,ok,bounds,extra,run⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
