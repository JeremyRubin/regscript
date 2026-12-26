import BaseEntry

/-! Route the nibble using the two vector tests before fixed-width lookup. -/
namespace RegScript.RV64.SailProof.Base

open Verifier CSource.BaseScan

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Select (code : List Insn) (l : Site) : Prop where
  enter : ∀ op v, runSegment code op 6 l.start v =
    let sp := op.plus (v 2) (2^64-32)
    let t := put (put (put v 2 sp) 12 (op.plus 0 14)) 8 (op.plus (v 10) 0)
    Spill.save op v sp
      (if v 11 = op.plus 0 14
        then .tail (address (l.start+21)) t else .tail (address (l.start+6)) t) slots
  join : ∀ op w, runSegment code op 2 (l.start+6) w =
    let t := put w 10 (op.plus 0 6)
    if w 11 ≠ op.plus 0 6 then .tail (address (l.start+34)) t else .tail (address (l.start+8)) t

def target (i : Nat) := if i = 14 then 21 else if i ≠ 6 then 34 else 8

variable {domain : Nat → Prop} {v w : Registers} {pc p len fuel : Nat}
  {s : Cpu} {m : RAM} {text : List Nat} {l : Site} {bs : List UInt8}

def opened (v : Registers) := put (put (put v 2 (base v)) 12 14) 8 (v 10)

theorem opened_live (v : Registers) : Live v (opened v) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i quiet sp free
  have ne : i ≠ 8 ∧ i ≠ 12 := by simp [slots, volatile] at free quiet; omega
  simp only [opened, put, sp, ne, ↓reduceIte]

theorem Select.run (code : Select (loadLinked text 0) l) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel l.start v m)
    (r : Resources domain v p len pc) :
    ∃ cost t, Active v m t (saved v m) ∧ t 11 = v 11 ∧
      Link.AtPC text domain s cost (l.start+target (v 11)) t (saved v m) := by
  have first : Link.AtPC text domain s (fuel+6)
      (if v 11 = 14 then l.start+21 else l.start+6) (opened v) (saved v m) := by
    have := r.room
    have := r.fits 2
    have sp : rv.plus (v 2) (2^64-32) = base v := by
      change (v 2+(2^64-32)) % 2^64 = v 2-32
      omega
    apply hit.then_segment image (by decide)
    rw [code.enter, sp, show rv.plus 0 14 = 14 by rfl,
      show rv.plus (v 10) 0 = v 10 from Nat.mod_eq_of_lt (r.fits 10)]
    apply Link.Reaches.save (size := 32) (by rw [r.top]; omega) (fun x mem => (slots_bound x mem).2)
    split <;> exact Link.Reaches.tail _ _ _ _
  have live : Active v m (opened v) (saved v m) :=
    ⟨opened_live v, fun i away _ => r.unchanged i away, fun _ _ _ => rfl⟩
  unfold target
  split
  · rename_i chain
    rw [if_pos chain] at first
    exact ⟨_, _, live, rfl, first⟩
  rename_i other
  rw [if_neg other] at first
  have pick := code.join rv (opened v)
  dsimp only at pick
  rw [show opened v 11 = v 11 from rfl, show rv.plus 0 6 = 6 by rfl] at pick
  split
  · rename_i ne
    rw [if_pos ne] at pick
    exact ⟨_, _, live.write 10 6 (by decide), rfl, first.then_tail image (by decide) pick⟩
  rename_i eq
  rw [if_neg eq] at pick
  exact ⟨_, _, live.write 10 6 (by decide), rfl, first.then_tail image (by decide) pick⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Base
