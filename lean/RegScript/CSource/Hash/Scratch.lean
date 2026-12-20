import RegScript.CSource.Hash.Algorithms

namespace RegScript.CSource.HashScratch

/-- The last counter byte is overwritten before the call. Only the
preceding bytes need an invariant across iterations. -/
structure Counter (width : Nat) (buf : Bytes) : Prop where
  capacity : buf.length = 8
  zeros : buf.take (width-1) = List.replicate (width-1) 0

def put (buf : Bytes) (width j : Nat) := buf.set (width-1) j.toUInt8

theorem Counter.store {buf : Bytes} {width : Nat} (ok : Counter width buf) (j : Nat) :
    Counter width (put buf width j) := by
  unfold put
  exact ⟨List.length_set.trans ok.capacity, (List.take_set_of_le (Nat.le_refl _)).trans ok.zeros⟩

theorem Counter.read {buf : Bytes} {width : Nat} (ok : Counter width buf)
    (lo : 1 ≤ width) (hi : width ≤ 8) (j : Nat) :
    (put buf width j).take width = ChainRound.counter width j := by
  have inside : width - 1 < (put buf width j).length := by
    rw [(ok.store j).capacity]
    omega
  have last := List.take_succ_eq_append_getElem inside
  rw [Nat.sub_add_cancel lo] at last
  rw [last, (ok.store j).zeros, ChainRound.counter_eq _ _ hi]
  exact congrArg (fun b => List.replicate (width-1) 0 ++ [b])
    (List.getElem_set_self (a := j.toUInt8) (l := buf) (i := width-1) inside)

theorem digest_length {ctx : VM.Context} {parts : List Bytes} {bs : Bytes}
    (hit : Digest.call ctx .sha256 parts = some bs) : bs.length = 32 := by
  obtain ⟨o,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact o.property

theorem prefix_length {ctx : VM.Context} {parts : List Bytes} {n : Nat} {bs : Bytes}
    (size : n ≤ 32) (hit : HashExec.digestN ctx parts n = some bs) : bs.length = n := by
  obtain ⟨o,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [List.length_take,digest_length h,Nat.min_eq_left size]

end RegScript.CSource.HashScratch
