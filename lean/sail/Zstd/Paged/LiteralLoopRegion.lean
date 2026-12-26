import Zstd.Paged.LiteralLoopEnd
import Zstd.Paged.MatchStable
import Zstd.Paged.AdvanceState

/-! The only mutable objects touched by a literal fragment are its
    destination, its descriptor, and the output record. In particular
    partial decoding cannot overwrite spills or change the tape. -/
namespace RegScript.RV64.SailProof.ZstdOp.Paged.Literal

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {o : Output} {m a z : RAM} {s : Cpu}
  {w t u v : Registers} {fuel pos left n pc : Nat}


structure Region (domain : Nat → Prop) (w : Registers) (o : Output) : Prop where
  stack : Emit.CallStack domain w
  layout : o.Layout domain
  ptr : w 11 = o.ptr
  paged : o.start ≠ 0
  visit : o.visit ≠ 0 → ∃ pc, o.visit = address pc
  desc : w 2 ≤ w 12
  record : w 2 ≤ o.ptr
  buffer : w 2 ≤ o.base
  descRecord : w 12+92 ≤ o.ptr ∨ o.ptr+184 ≤ w 12
  descBuffer : w 12+92 ≤ o.base ∨ o.base+131072 ≤ w 12
  descTape : w 12+92 ≤ o.start ∨ o.start+o.tape.size ≤ w 12

def Written (w : Registers) (o : Output) (a z : RAM) (pos n : Nat) :=
  ∀ i, (i < w 12 ∨ w 12+92 ≤ i) → (i < o.address pos ∨ o.address pos+n ≤ i) →
    z i = o.install a pos i

structure Piece (o : Output) (pos left n : Nat) : Prop where
  live : 0 < n
  fits : n ≤ left
  size : pos+left ≤ o.size
  room : pos%2048+n ≤ 2048

theorem Piece.of_min (h : pos+left ≤ o.size) (live : 0 < left) :
    Piece o pos left (min left (2048-pos%2048)) :=
  ⟨by omega,by omega,h,by omega⟩

theorem Piece.range (p : Piece o pos left n) :
    o.base ≤ o.address pos ∧ o.address pos+n ≤ o.base+131072 := by
  have := o.slot_lt (pos/2048)
  have := p.room
  unfold Output.address Output.page
  omega

theorem Written.spills (write : Written w o a z pos n) (space : Region domain w o)
    (p : Piece o pos left n) (saved : Spills w m a) : Spills w m z := by
  have := p.range
  have := space.desc
  have := space.record
  have := space.buffer
  intro i lo hi
  rw [write i (by omega) (by omega),o.install_outside _ _ i (by omega),saved i lo hi]

theorem Spills.advance (saved : Spills w m z) (space : Region domain w o) (pos n : Nat) :
    Spills w m (o.after z pos n) := by
  have := space.record
  intro i lo hi
  rw [Output.after,store_outside _ _ _ _ _ (by omega),saved i lo hi]

theorem Written.fragment (write : Written w o a z pos n) (space : Region domain w o)
    (p : Piece o pos left n) (stored : o.Stored a) (current : o.At a pos) :
    Fragment domain o z pos n := by
  have := p.range
  have := p.size
  have := p.fits
  have := p.live
  have := space.descRecord
  have := space.descTape
  have := space.layout.recordBuffer
  have := space.layout.bufferTape
  have record (i : Nat) (lo : o.ptr ≤ i) (hi : i < o.ptr+184) : z i = o.install a pos i :=
    write i (by omega) (by omega)
  refine ⟨space.layout,(stored.install space.layout pos).same (fun i l b _ _ => record i l b)
    (fun i l b => write i (by omega) (by omega)),?_,?_,p.live,by omega,p.room,space.visit⟩
  · refine (read_same _ _ ?_).trans current.position
    intro i lo hi
    rw [record i (by omega) (by omega),o.install_outside _ _ i (by omega)]
  exact (read_same _ _ (fun i l b => record i (by omega) (by omega))).trans
    (current.install space.layout (by omega)).1

/-- Independent of success, rejection, and the number of host visits. -/
def Outside (w : Registers) (o : Output) (m a : RAM) :=
  ∀ i, (i < Emit.sp w ∨ w 2 ≤ i) → (i < w 12 ∨ w 12+92 ≤ i) →
    (i < o.ptr+8 ∨ o.ptr+12 ≤ i) → (i < o.ptr+24 ∨ o.ptr+160 ≤ i) →
    (i < o.base ∨ o.base+131072 ≤ i) → a i = m i

theorem Outside.saved (space : Region domain w o) (m : RAM) :
    Outside w o m (Emit.saved w m) := by
  have := space.stack.top
  intro i stack _ _ _ _
  apply Spill.untouched_byte
  intro x mem
  have := Emit.inside x mem
  omega

theorem Outside.write (prev : Outside w o m a) (write : Written w o a z pos n)
    (p : Piece o pos left n) : Outside w o m z := by
  have := p.range
  intro i stack desc size owner buffer
  rw [write i desc (by omega),o.install_outside _ _ _ owner,prev i stack desc size owner buffer]

theorem Outside.advance (prev : Outside w o m z) (pos n : Nat) :
    Outside w o m (o.after z pos n) := by
  intro i stack desc size owner buffer
  rw [Output.after,store_outside _ _ _ _ _ size,prev i stack desc size owner buffer]

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Paged.Literal
