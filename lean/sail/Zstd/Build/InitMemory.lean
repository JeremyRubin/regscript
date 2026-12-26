import Zstd.Build.State

/-! After processing a prefix, the counters form a prefix of the local
    array. The symbols for -1 frequencies form a suffix of the table,
    in reverse order because the store uses --high. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Zstd.BuildFse

noncomputable section

set_option maxHeartbeats 500000

def high (log : Nat) (done : List Int) := 2^log - (rare done).length

def lower (hi : Nat) (f : Int) := if f = -1 then hi-1 else hi

def putRare (w : Registers) (m : RAM) (hi i : Nat) (f : Int) :=
  if f = -1 then storeLE m 1 (sym w (hi-1)) i else m

def putInit (w : Registers) (m : RAM) (hi i : Nat) (f : Int) :=
  storeLE (putRare w m hi i f) 2 (counters w + 2 * i) f.natAbs

structure InitData (w : Registers) (m : RAM) (log : Nat) (done : List Int) (a : RAM) : Prop where
  capacity : (rare done).length ≤ 2^log
  next : ∀ i f, done[i]? = some f → readLE a 2 (counters w + 2 * i) = f.natAbs
  tail : Symbols w a (high log done) (rare done)
  keep : Outside w log m a

structure InitItem (w : Registers) (a : RAM) (log : Nat) (freq : List Int)
    (hi i : Nat) (f : Int) : Prop where
  slot : i < freq.length
  lo : -1 ≤ f
  bound : f ≤ 512
  limit : hi ≤ 2^log
  room : f = -1 → 0 < hi
  value : readLE a 2 (w 12 + 2 * i) = encoded f

variable {domain : Nat → Prop} {w : Registers} {m a : RAM}
  {log hi i : Nat} {freq done rest : List Int} {f : Int}

private theorem rare_append (xs ys : List Int) :
    rare (xs ++ ys) = rare ys xs.length ++ rare xs := by
  simp [rare, List.zipIdx_append]

private theorem rare_step (xs : List Int) (f : Int) :
    rare (xs ++ [f]) = if f = -1 then xs.length :: rare xs else rare xs := by
  rw [rare_append]
  split <;> simp_all [rare]

theorem high_step (log : Nat) (xs : List Int) (f : Int) :
    high log (xs ++ [f]) = lower (high log xs) f := by
  unfold high lower
  rw [rare_step]
  split <;> simp <;> omega

theorem InitData.item (p : InitData w m log done a) (h : Frame domain w log freq)
    (data : Frequencies w m freq) (eq : freq = done ++ f :: rest) :
    InitItem w a log freq (high log done) done.length f := by
  have len : done.length < freq.length := by simp [eq]
  have ⟨lo,bound⟩ := h.valid.range f (by simp [eq])
  have := h.limit
  refine ⟨len,lo,by omega,Nat.sub_le _ _,?_,?_⟩
  · intro neg
    have total := h.valid.total
    have step : freq = (done ++ [f]) ++ rest := by simp [eq]
    rw [step, rare_append, rare_step, if_pos neg, List.length_append, List.length_cons] at total
    unfold high
    omega
  refine Eq.trans (read_same (other := m) _ _ ?_) (data _ _ ?_)
  · have := h.inputStack
    have := h.separate
    exact fun j lo hi => p.keep j (by omega) (by omega)
  rw [eq,List.getElem?_append_right (by omega)]
  simp

private theorem keepRare (w : Registers) (m : RAM) (hi i : Nat) (f : Int)
    (j : Nat) (away : j < sym w (hi-1) ∨ sym w (hi-1)+1 ≤ j) :
    putRare w m hi i f j = m j := by
  unfold putRare
  split
  · exact store_outside _ _ _ _ _ away
  rfl

theorem InitData.advance (p : InitData w m log done a) (h : Frame domain w log freq)
    (item : InitItem w a log freq (high log done) done.length f) :
    InitData w m log (done ++ [f]) (putInit w a (high log done) done.length f) := by
  have := h.stackTop
  have := h.tableStack
  have := h.valid.cap
  have := item.slot
  have := item.bound
  have := item.lo
  have := item.limit
  have fit : done.length < 256 := by omega
  have small : f.natAbs < 256^2 := by omega
  have place : sp w ≤ counters w + 2 * done.length ∧
      counters w + 2 * done.length + 2 ≤ w 2 := by unfold counters; omega
  have size : 0 < 2^log := Nat.pow_pos (by decide)
  have table : w 10 ≤ sym w (high log done-1) ∧
      sym w (high log done-1)+1 ≤ w 10+4 * 2^log := by unfold sym; omega
  have cap := p.capacity
  refine ⟨?_,?_,?_,?_⟩
  · rw [rare_step]
    split
    · have room := item.room (by assumption)
      unfold high at room
      rw [List.length_cons]
      omega
    exact cap
  · intro i x atI
    by_cases old : i < done.length
    · rw [List.getElem?_append_left old] at atI
      refine Eq.trans (read_same (other := a) _ _ ?_) (p.next i x atI)
      intro j lo hi
      rw [putInit,store_outside _ _ _ _ _ (by omega)]
      unfold counters at *
      exact keepRare _ _ _ _ _ j (by omega)
    have len := (List.getElem?_eq_some_iff.mp atI).choose
    simp only [List.length_append,List.length_singleton] at len
    have last : i = done.length := by omega
    subst i
    rw [List.getElem?_append_right (by omega)] at atI
    simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at atI
    subst x
    exact read_store _ _ _ _ small
  · let b := putRare w a (high log done) done.length f
    have saved (j : Nat) (within : j < 2^log) :
        readLE (putInit w a (high log done) done.length f) 1 (sym w j) =
          readLE b 1 (sym w j) := by
      refine read_same _ _ ?_
      intro k lo hi
      unfold sym at lo hi
      exact store_outside _ _ _ _ _ (by omega)
    have prev (j x : Nat) (atJ : (rare done)[j]? = some x) :
        readLE (putInit w a (high log done) done.length f) 1 (sym w (high log done+j)) = x := by
      have len := (List.getElem?_eq_some_iff.mp atJ).choose
      rw [saved _ (by unfold high; omega)]
      refine Eq.trans (read_same (other := a) _ _ ?_) (p.tail j x atJ)
      intro k lo hi
      unfold b putRare
      split
      · have := item.room (by assumption)
        unfold sym at *
        exact store_outside _ _ _ _ _ (by omega)
      rfl
    rw [rare_step,high_step]
    by_cases neg : f = -1
    · rw [if_pos neg,lower,if_pos neg]
      have := item.room neg
      intro j x atJ
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at atJ
        subst x
        rw [Nat.add_zero,saved _ (by omega)]
        unfold b putRare
        rw [if_pos neg]
        exact read_store _ _ _ _ fit
      | succ j =>
        rw [show high log done-1 + j.succ = high log done+j by omega]
        exact prev j x atJ
    rw [if_neg neg,lower,if_neg neg]
    exact prev
  intro j stack tableAway
  rw [putInit,store_outside _ _ _ _ _ (by omega),keepRare _ _ _ _ _ _ (by omega)]
  exact p.keep j stack tableAway

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
