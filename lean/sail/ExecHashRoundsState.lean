import ExecHashRoundsCounter
import ExecHashRoundsCopy
import RegScript.Base

/-! The helper can overwrite its own frame, the output bytes and the
  two extra descriptors. All earlier descriptor words stay live. -/
namespace RegScript.RV64.SailProof.HashOp.Rounds

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w : Registers} {s : Cpu} {m a z : RAM}
  {text : List Nat} {pc helper fuel i table : Nat} {parts : List Bytes}
  {value seed reply : Bytes} {svc : Link.Services}

def Outside (v : Registers) (p n : Nat) :=
  p+n ≤ base v ∨ last v+32 ≤ p ∨ n = 0

def Stable (v : Registers) (a m : RAM) :=
  ∀ j, j < base v ∨ last v+32 ≤ j ∨ v 11 ≤ j ∧ j < last v → a j = m j

structure Setup (domain : Nat → Prop) (svc : Link.Services) (v : Registers) (pc table : Nat)
    (m : RAM) (parts : List Bytes) (seed : Bytes) : Prop where
  stack : Stack domain v pc
  lo : v 2 ≤ v 28
  hi : v 28+32 ≤ v 11
  dest : Mapped domain (v 14) (v 28)
  size : v 14 ≤ 32
  low : 1 ≤ v 17
  high : v 17 ≤ 8
  stop : v 16 ≤ 255
  order : v 15 < v 16
  count : v 12 = parts.length
  bound : v 12 ≤ 62
  room : last v+32 ≤ 2^64
  mapped : Mapped domain (16*(v 12+2)) (v 11)
  machine : Mapped domain 352 (v 10)
  fits : v 10+352 ≤ 2^64
  above : last v+32 ≤ v 10
  field : readLE m 8 (v 10+8) = table
  callbacks : Mapped domain 72 table
  limit : table+72 ≤ 2^64
  safe : Outside v table 72
  user : readLE m 8 table = svc.user
  target : readLE m 8 (table+40) = address svc.digestPC
  ptr : SourceOp.Borrow domain m (v 13) seed
  len : seed.length = v 14
  original : Outside v (v 13) seed.length
  spans : ∀ j bs, parts[j]? = some bs →
    ∃ p, readLE m 8 (v 11+16*j) = p ∧ readLE m 8 (v 11+16*j+8) = bs.length ∧
      SourceOp.Borrow domain m p bs ∧ Outside v p bs.length

structure Current (domain : Nat → Prop) (v : Registers) (m a : RAM) (value : Bytes) : Prop where
  saved : Stable v a m
  counter : Counter a (base v+32) (v 17)
  first : readLE a 8 (last v) = base v+32
  width : readLE a 8 (last v+8) = v 17
  state : ∃ p, readLE a 8 (last v+16) = p ∧ readLE a 8 (last v+24) = value.length ∧
    SourceOp.Borrow domain a p value ∧ (p+value.length ≤ base v ∨ v 2 ≤ p ∨ value = [])

theorem Setup.start (h : Setup domain svc v pc table m parts seed) :
    Current domain v m (initial v m) seed := by
  have := h.lo
  have := h.hi
  have := h.stack.top
  have before : v 11 ≤ last v := by unfold last; omega
  obtain ⟨zero, first, width, ptr, len⟩ := initial.words h.stack (by omega) m
  have saved : Stable v (initial v m) m :=
    fun j ok => initial.keep h.stack.room (by omega) (by omega)
  have safe := h.original
  unfold Outside at safe
  refine ⟨saved, .initial zero h.high, first, width, v 13, ptr, len.trans h.len.symm,
    h.ptr.keep (fun j lo hi => saved j (by omega)), ?_⟩
  by_cases empty : seed = []
  · exact .inr (.inr empty)
  have := List.length_pos_iff.mpr empty
  exact (show v 13+seed.length ≤ base v ∨ v 2 ≤ v 13 by omega).imp_right Or.inl

def nextRAM (v : Registers) (a : RAM) (i : Nat) := setCounter a (base v+32) (v 17) i

theorem Current.store (h : Setup domain svc v pc table m parts seed)
    (cur : Current domain v m a value) (i : Nat) : Stable v (nextRAM v a i) m := by
  have := h.high
  have := h.lo
  have := h.hi
  have := h.stack.top
  have : v 11 ≤ last v := by unfold last; omega
  exact fun j ok => (store_outside _ _ _ _ _ (by omega)).trans (cur.saved j ok)

theorem Current.written (h : Setup domain svc v pc table m parts seed)
    (cur : Current domain v m a value)
    (write : Link.outputRAM (nextRAM v a i) (base v) 32 reply z) : Stable v z m := by
  have := h.lo
  have := h.hi
  have := h.stack.top
  have : v 11 ≤ last v := by unfold last; omega
  exact fun j ok => (write.1 j (by omega)).trans (cur.store h i j ok)

theorem Current.advance (h : Setup domain svc v pc table m parts seed)
    (cur : Current domain v m a value)
    (write : Link.outputRAM (nextRAM v a i) (base v) 32 reply z)
    (len : reply.length = 32)
    (span : SourceOp.Borrow domain (copyRAM v z) (v 28) (reply.take (v 14))) :
    Current domain v m (copyRAM v z) (reply.take (v 14)) := by
  have := h.lo
  have := h.hi
  have := h.stack.top
  have := h.size
  have := h.high
  have : v 11 ≤ last v := by unfold last; omega
  have stable := cur.written h write
  obtain ⟨ptr, size⟩ := copyRAM.words h.stack z
  have same : ∀ j, last v ≤ j → j < last v+16 → copyRAM v z j = a j := by
    intro j lo hi
    refine (copyRAM.keep (by omega) (by omega)).trans ((write.1 j (by omega)).trans ?_)
    exact store_outside _ _ _ _ _ (by omega)
  refine ⟨fun j ok => (copyRAM.keep (by omega) (by omega)).trans (stable j ok), ?_,
    (read_same _ _ (fun j lo hi => same j (by omega) (by omega))).trans cur.first,
    (read_same _ _ (fun j lo hi => same j (by omega) (by omega))).trans cur.width,
    v 28, ptr, ?_, span, .inr (.inl h.lo)⟩
  · exact (cur.counter.set (i := i)).keep (fun j lo hi =>
      (copyRAM.keep (by omega) (by omega)).trans (write.1 j (by omega)))
  rw [List.length_take, Nat.min_eq_left (by omega)]
  exact size

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.HashOp.Rounds
