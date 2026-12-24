import BaseEntry

/-! Route the nibble using the linked signed branch and two pairs of tests. -/
namespace RegScript.RV64.SailProof.Base

open Verifier CSource.BaseScan

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Pair (code : List Insn) (start off a b yes other : Nat) : Prop where
  first : ∀ op w, runSegment code op 2 (start+off) w =
    let t := put w 10 (op.plus 0 a)
    if w 11 = op.plus 0 a then .tail (address (start+yes)) t else .tail (address (start+off+2)) t
  second : ∀ op w, runSegment code op 2 (start+off+2) w =
    let t := put w 10 (op.plus 0 b)
    if w 11 ≠ op.plus 0 b then .tail (address (start+40)) t else .tail (address (start+other)) t

structure Select (code : List Insn) (l : Site) : Prop where
  enter : ∀ op v, runSegment code op 6 l.start v =
    let sp := op.plus (v 2) (2^64-32)
    let t := put (put (put v 2 sp) 12 (op.plus 0 11)) 8 (op.plus (v 10) 0)
    Spill.save op v sp
      (if op.signedKey (op.plus 0 11) < op.signedKey (v 11)
        then .tail (address (l.start+23)) t else .tail (address (l.start+6)) t) slots
  low : Pair code l.start 6 1 6 47 10
  high : Pair code l.start 23 12 14 60 27

def target (i : Nat) :=
  if 11 < i then (if i = 12 then 60 else if i ≠ 14 then 40 else 27)
  else (if i = 1 then 47 else if i ≠ 6 then 40 else 10)

variable {domain : Nat → Prop} {v w : Registers} {pc p len fuel : Nat}
  {s : Cpu} {m : RAM} {text : List Nat} {l : Site} {bs : List UInt8}

theorem Pair.run {start off a b yes other : Nat}
    (pair : Pair (loadLinked text 0) start off a b yes other)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (start+off) w m)
    (live : Live v w) (op : w 11 = v 11) (x : a < 2^64) (y : b < 2^64) :
    ∃ cost t, Live v t ∧ t 11 = v 11 ∧
      Link.AtPC text domain s cost (start+(if v 11 = a then yes else if v 11 ≠ b then 40 else other))
        t m := by
  have left := pair.first rv w
  dsimp only at left
  rw [op, show rv.plus 0 a = a by change (0+a) % 2^64 = a; rw [Nat.zero_add, Nat.mod_eq_of_lt x]]
    at left
  have next := live.write 10 a (by decide)
  split
  · rename_i eq
    rw [if_pos eq] at left
    exact ⟨_, _, next, op, hit.then_tail image (by decide) left⟩
  rename_i ne
  rw [if_neg ne] at left
  have step := hit.then_tail image (by decide) left
  have right := pair.second rv (put w 10 a)
  dsimp only at right
  rw [show put w 10 a 11 = v 11 from op,
    show rv.plus 0 b = b by change (0+b) % 2^64 = b; rw [Nat.zero_add, Nat.mod_eq_of_lt y]]
    at right
  split
  · rename_i ne'
    rw [if_pos ne'] at right
    exact ⟨_, _, next.write 10 b (by decide), op, step.then_tail image (by decide) right⟩
  rename_i eq
  rw [if_neg eq] at right
  exact ⟨_, _, next.write 10 b (by decide), op, step.then_tail image (by decide) right⟩

def opened (v : Registers) := put (put (put v 2 (base v)) 12 11) 8 (v 10)

theorem opened_live (v : Registers) : Live v (opened v) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i quiet sp free
  have ne : i ≠ 8 ∧ i ≠ 12 := by simp [slots, volatile] at free quiet; omega
  simp only [opened, put, sp, ne, ↓reduceIte]

theorem Select.run (code : Select (loadLinked text 0) l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel l.start v m)
    (r : Resources domain v p len pc) (bound : v 11 < 16) :
    ∃ cost t, Active v m t (saved v m) ∧ t 11 = v 11 ∧
      Link.AtPC text domain s cost (l.start+target (v 11)) t (saved v m) := by
  have first : Link.AtPC text domain s (fuel+6)
      (if 11 < v 11 then l.start+23 else l.start+6) (opened v) (saved v m) := by
    have := r.room
    have := r.fits 2
    have sp : rv.plus (v 2) (2^64-32) = base v := by
      change (v 2+(2^64-32)) % 2^64 = v 2-32
      omega
    have sign : rv.signedKey 11 < rv.signedKey (v 11) ↔ 11 < v 11 :=
      (show ∀ i : Fin 16, rv.signedKey 11 < rv.signedKey i.val ↔ 11 < i.val by
        decide +kernel) ⟨v 11,bound⟩
    apply hit.then_segment image (by decide)
    rw [code.enter, sp, show rv.plus 0 11 = 11 by rfl,
      show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (r.fits 10)]
    apply Link.Reaches.save (size := 32) (by rw [r.top]; omega) (fun x mem => (slots_bound x mem).2)
    simp only [sign]
    split <;> exact Link.Reaches.tail _ _ _ _
  unfold target
  split
  · rename_i high
    rw [if_pos high] at first
    obtain ⟨_, _, live, op, next⟩ := code.high.run image first (opened_live v) rfl (by decide) (by decide)
    exact ⟨_, _, ⟨live, fun i away _ => r.unchanged i away, fun _ _ _ => rfl⟩, op, next⟩
  rename_i low
  rw [if_neg low] at first
  obtain ⟨_, _, live, op, next⟩ := code.low.run image first (opened_live v) rfl (by decide) (by decide)
  exact ⟨_, _, ⟨live, fun i away _ => r.unchanged i away, fun _ _ _ => rfl⟩, op, next⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Base
