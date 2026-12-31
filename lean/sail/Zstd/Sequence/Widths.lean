import Zstd.Sequence.OffsetReject
import Zstd.Sequence.Fetch
import Zstd.Sequence.LengthWidths
import Zstd.Sequence.LoopMemory

/-! Check the sum of the three extra widths before extracting the
    offset, match length or literal length from the loaded word. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u v r t : Registers} {m a : RAM}
  {work fuel room pc literals : Nat} {q : SequenceStart} {l o d : Zstd.Entry}

namespace Block

structure WidthsReady (u v r : Registers) (work : Nat) (a : RAM) (q : SequenceStart)
    (l o d : Zstd.Entry) : Prop extends Fetched u v r work a q l o d where
  ll : Zstd.Wire.llBits[l.symbol]? = some (r 6)
  ml : Zstd.Wire.mlBits[d.symbol]? = some (r 17)
  used : r 7 = o.symbol+r 17+r 6
  llWidth : r 6 ≤ 16
  mlWidth : r 17 ≤ 16
  total : r 7 ≤ 49

theorem Fetched.widths (fetch : Fetched u v r work a q l o d)
    (regs : LoopRegs u v work room q)
    (rom : Link.Rodata domain dataAddress rodata a)
    (lit : l.symbol < 36) (mat : d.symbol < 53) (allowed : o.symbol ≤ 17)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+1021) r a) :
    ∃ b, WidthsReady u v b work a q l o d ∧
      Link.AtPC text domain s (fuel+11) (if q.left < b 7 then ZstdPC.block+502 else ZstdPC.block+1032) b a := by
  obtain ⟨b,_,ll,sum,ml,x,y,small,same,done⟩ :=
    zstdLengthWidths hit (by rw [fetch.length]; exact lit) (by rw [fetch.matchLen]; exact mat)
      (by rw [fetch.offset]; exact allowed) rom
  rw [fetch.length] at ll
  rw [fetch.matchLen] at ml
  rw [fetch.kept 31 (by decide),regs.bits] at done
  rw [fetch.offset,Nat.add_comm (b 17)] at sum
  refine ⟨b,⟨?_,ll,ml,sum,x,y,small⟩,done⟩
  refine ⟨(same 13 (by decide)).trans fetch.length,(same 10 (by decide)).trans fetch.offset,
    (same 16 (by decide)).trans fetch.matchLen,(same 15 (by decide)).trans fetch.llRow,
    (same 12 (by decide)).trans fetch.ofRow,(same 14 (by decide)).trans fetch.mlRow,
    (same 11 (by decide)).trans fetch.word,(same 19 (by decide)).trans fetch.shift,?_⟩
  intro i free
  simp at free
  rw [same i (by simp; omega),fetch.kept i (by simp; omega)]

end Block

theorem DirectHeaderResult.widths
    (res : DirectHeaderResult domain v m pc literals (some (some q)) s)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.symbol < 36) (mat : d.symbol < 53) (allowed : o.symbol ≤ 17) :
    ∃ w u t a n r z b p, DirectFirst domain v m w u t a ∧
      Block.Region domain u (frameRAM v a) (v 10) ∧
      Block.literalCount u (frameRAM v a) = literals ∧
      Block.TablesReady u (frameRAM v a) (v 10) r z q.tables q.input ∧
      Block.StartInput domain u r z ∧ Block.startExit u z = 825 ∧ q.Bounds ∧
      Block.LoopRegs u b (v 10) (v 14-literals) q ∧
      Block.WidthsReady u b p (v 10) (Block.loopRAM u r z q) q l o d ∧
      Link.AtPC text domain s n (if q.left < p 7 then ZstdPC.block+502 else ZstdPC.block+1032) p
        (Block.loopRAM u r z q) := by
  obtain ⟨w,u,t,a,n,r,z,b,ctx,region,num,ready,input,ok,bounds,regs,hit⟩ := res
  have slots := ready.initialSlots region ok bounds
  have size : q.input.size ≤ 131072 := by rw [← ready.cursor.len]; exact input.size
  obtain ⟨c,rows,loaded⟩ := regs.fetch region slots bounds size ll off ml allowed hit
  obtain ⟨p,fields,done⟩ := rows.widths regs (ready.loopROM region) lit mat allowed loaded
  exact ⟨w,u,t,a,_,r,z,b,p,ctx,region,num,ready,input,ok,bounds,regs,fields,done⟩

theorem DirectHeaderResult.rejectTruncated {x y : Nat}
    (res : DirectHeaderResult domain v m pc literals (some (some q)) s)
    (h : DirectEntry domain v) (link : v 1 = address pc) (above : v 2 ≤ v 10)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d)
    (lit : l.symbol < 36) (mat : d.symbol < 53) (allowed : o.symbol ≤ 17)
    (mx : Zstd.Wire.mlBits[d.symbol]? = some x) (ly : Zstd.Wire.llBits[l.symbol]? = some y)
    (short : q.left < o.symbol+x+y) : DirectFailure domain v pc s := by
  obtain ⟨w,u,t,a,n,r,z,b,p,ctx,_,_,ready,_,_,_,regs,fields,done⟩ :=
    res.widths ll off ml lit mat allowed
  have used := fields.used
  rw [Option.some.inj (fields.ml.symm.trans mx),Option.some.inj (fields.ll.symm.trans ly)] at used
  rw [if_pos (by omega)] at done
  have fixed : Block.Fixed u p := by
    refine ⟨(fields.kept 2 (by decide)).trans regs.stack,?_⟩
    intro i quiet other free
    have same := regs.kept i quiet other free
    simp [volatile] at quiet
    simp [Block.slots] at free
    rw [fields.kept i (by simp; omega),same]
  exact ctx.unwind h link fixed (ctx.loopReturn h above ready.stable) done

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
