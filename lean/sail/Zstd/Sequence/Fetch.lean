import Zstd.Sequence.Lookup
import Zstd.Sequence.Refill
import Zstd.Sequence.LengthRows

/-! The sequence loop fetches the offset symbol before reloading the
    bit window. With an accepted offset it fetches both length symbols
    and keeps the three row addresses live for the state transitions. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {u v r : Registers} {m a : RAM}
  {work fuel room : Nat} {q : SequenceStart} {l o d : Zstd.Entry}

def nextBytes (q : SequenceStart) := (q.left+7)/8

def rawWindow (u : Registers) (a : RAM) (q : SequenceStart) :=
  readLE a (min (nextBytes q) 8) (u 11+u 12-q.input.size+(nextBytes q-8)) * 256^(8-nextBytes q)

structure Fetched (u v r : Registers) (work : Nat) (a : RAM) (q : SequenceStart)
    (l o d : Zstd.Entry) : Prop where
  length : r 13 = l.symbol
  offset : r 10 = o.symbol
  matchLen : r 16 = d.symbol
  llRow : r 15 = work+4*q.ll
  ofRow : r 12 = work+2048+4*q.off
  mlRow : r 14 = work+3072+4*q.ml
  word : r 11 = rawWindow u a q
  shift : r 19 = 63
  kept : ∀ i, i ∉ [5,6,7,10,11,12,13,14,15,16,17,19] → r i = v i

theorem LoopRegs.fetch (regs : LoopRegs u v work room q)
    (region : Region domain u m work)
    (st : StateSlots u work a q.input q.tables q.ll q.off q.ml) (bounds : q.Bounds)
    (size : q.input.size ≤ 131072)
    (ll : q.tables.ll.entries[q.ll]? = some l) (off : q.tables.off.entries[q.off]? = some o)
    (ml : q.tables.ml.entries[q.ml]? = some d) (allowed : o.symbol ≤ 17)
    (hit : Link.AtPC text domain s fuel (ZstdPC.block+958) v a) :
    ∃ t, Fetched u v t work a q l o d ∧
      Link.AtPC text domain s (fuel+8+refillSteps (nextBytes q)+10) (ZstdPC.block+1021) t a := by
  obtain ⟨e,b,found,sym,ptr,same,guarded⟩ := regs.offset region st bounds hit
  have eq := Option.some.inj (found.symm.trans off)
  subst e
  rw [if_neg (Nat.not_lt.mpr allowed)] at guarded
  have stk := (same 2 (by decide)).trans regs.stack
  have pos := (same 31 (by decide)).trans regs.bits
  have count : (b 31+7)/8 = nextBytes q := by rw [pos,nextBytes]
  have n : nextBytes q ≤ q.input.size := by
    have := bounds.remaining
    unfold nextBytes
    omega
  have := bounds.remaining
  have := st.cursor.bound
  have := region.input.range
  have := region.input.top
  have := region.input.fits 2
  have := region.dest
  obtain ⟨c,word,_,base,shift,hold,loaded⟩ :=
    zstdRefill guarded ((same 15 (by decide)).trans regs.maxShift) count (by omega)
      (by omega : u 11+u 12-q.input.size+nextBytes q < 2^64) (by omega)
      (fun i lo hi => region.input.mapped i (by omega) (by omega))
      (by rw [stk]; exact st.base)
      (fun i lo hi => region.input.source i (by omega) (by omega))
      (fun i lo hi => region.input.mapped i (by omega) (by omega))
  rw [stk,st.matchPtr] at base
  have stack := (hold 2 (by decide)).trans stk
  have lit : q.ll < 512 :=
    Nat.lt_of_lt_of_le bounds.lengths (Nat.pow_le_pow_right (by decide) st.ll.limit)
  have mat : q.ml < 512 :=
    Nat.lt_of_lt_of_le bounds.matchLengths (Nat.pow_le_pow_right (by decide) st.ml.limit)
  have llBase := (hold 9 (by decide)).trans ((same 9 (by decide)).trans regs.base)
  obtain ⟨t,x,mp,lp,y,keep,done⟩ := zstdLengthRows loaded (by omega)
    (fun i lo hi => region.input.mapped i (by omega) (by omega))
    (by rw [stack]; exact st.lengthIndex)
    (fun i lo hi => region.input.mapped i (by omega) (by omega))
    (by rw [stack]; exact st.matchIndex) lit mat llBase base (by omega) region.table
  refine ⟨t,⟨x.trans (st.ll.rows.2 _ _ ll).2.1,
    (keep 10 (by decide)).trans ((hold 10 (by decide)).trans sym),
    y.trans (st.ml.rows.2 _ _ ml).2.1,lp,
    (keep 12 (by decide)).trans ((hold 12 (by decide)).trans ptr),mp,
    (keep 11 (by decide)).trans word,(keep 19 (by decide)).trans shift,?_⟩,done⟩
  intro i free
  simp at free
  rw [keep i (by simp; omega),hold i (by simp; omega),same i (by simp; omega)]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
