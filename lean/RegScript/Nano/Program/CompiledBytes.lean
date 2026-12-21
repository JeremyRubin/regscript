import RegScript.Nano.Circuit.Compile
import RegScript.Model

namespace RegScript.NanoBase.Auth.Buffer
open Compile

/-- Both buffers have a presence lane per byte and a trailing overflow
row. A zero byte and the end marker have different representations. -/
private def rows (cap : Nat) := 2*(cap+1)

private def left (i : Fin (cap+1)) : Fin (rows cap) := ⟨i.val, by unfold rows; omega⟩
private def right (i : Fin (cap+1)) : Fin (rows cap) := ⟨cap+1+i.val, by unfold rows; omega⟩

private def lane (b : Option UInt8) (i : Fin 9) : Bool :=
  if i.val = 8 then b.isSome else (b.getD 0).toBitVec.getLsbD i.val

private def input (cap : Nat) (a b : Bytes) : Frame (rows cap * 9) :=
  pack fun r i => if r.val < cap+1 then lane a[r.val]? i else lane b[r.val-(cap+1)]? i

private theorem lane_inj (a b : Option UInt8) :
    (∀ j, lane a j = lane b j) ↔ a = b := by
  constructor
  · intro eq
    have both := eq 8
    cases a with
    | none => cases b <;> first | rfl | contradiction
    | some a =>
      cases b with
      | none => contradiction
      | some b =>
        apply congrArg some
        apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simpa [lane, show i ≠ 8 by omega] using eq ⟨i,by omega⟩
  · rintro rfl j; rfl

private def equalLane (a b : Bit r w) : Program r w :=
  .branch a (.branch b .skip .reject) (.branch b .reject .skip)

private def check (checks : List (Bit r w × Bit r w)) : Program r w :=
  checks.foldr (fun (a,b) rest => .seq (equalLane a b) rest) .skip

private theorem check_eq (checks : List (Bit r w × Bit r w)) (f : Frame (r*w)) :
    eval (check checks) f = if checks.all (fun (a,b) =>
      view f a.1 a.2 == view f b.1 b.2) then some f else none := by
  induction checks with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    change eval (.seq (equalLane a b) (check ps)) f = _
    cases l : view f a.1 a.2 <;> cases h : view f b.1 b.2 <;>
      simp [equalLane, eval, l, h, ih]

private def pairs (cap : Nat) : List (Bit (rows cap) 9 × Bit (rows cap) 9) :=
  (List.finRange cap).flatMap fun i =>
    let j : Fin (cap+1) := ⟨i.val,by omega⟩
    (List.finRange 9).map fun bit => ((left j,bit),(right j,bit))

def program (cap : Nat) : Program (rows cap) 9 :=
  let endAt : Fin (cap+1) := ⟨cap,by omega⟩
  .branch (left endAt,8) .reject (.branch (right endAt,8) .reject (check (pairs cap)))

def body (cap : Nat) : Body (rows cap * 9) := lower (program cap)

private theorem left_eq (a b : Bytes) (i : Fin (cap+1)) (j : Fin 9) :
    view (input cap a b) (left i) j = lane a[i.val]? j := by
  simp [input, view_pack, left, i.isLt]

private theorem right_eq (a b : Bytes) (i : Fin (cap+1)) (j : Fin 9) :
    view (input cap a b) (right i) j = lane b[i.val]? j := by
  simp [input, view_pack, right, show ¬cap+1+i.val < cap+1 by omega]

private theorem payload (cap : Nat) (a b : Bytes) :
    ((pairs cap).all (fun (l,r) => view (input cap a b) l.1 l.2 == view (input cap a b) r.1 r.2)) =
      decide (∀ i : Fin cap, a[i.val]? = b[i.val]?) := by
  apply Bool.eq_iff_iff.mpr
  simp [pairs, List.all_eq_true, left_eq, right_eq, lane_inj]

def equal (cap : Nat) (a b : Bytes) := (run (body cap) (input cap a b)).isSome

theorem equal_iff (cap : Nat) (a b : Bytes) :
    equal cap a b = true ↔ a = b ∧ a.length ≤ cap := by
  rw [equal, body, lower_correct]
  simp only [program, eval, left_eq, right_eq, check_eq, payload, lane, show (8 : Fin 9).val = 8 by rfl, if_true]
  by_cases la : a.length ≤ cap <;> by_cases lb : b.length ≤ cap
  · simp [List.getElem?_eq_none lb, la]
    constructor
    · intro h
      apply List.ext_getElem?
      intro i
      by_cases inside : i < cap
      · exact h ⟨i,inside⟩
      · simp [List.getElem?_eq_none (by omega : a.length ≤ i), List.getElem?_eq_none (by omega : b.length ≤ i)]
    · rintro rfl i; rfl
  · have inside : cap < b.length := by omega
    have diff : a ≠ b := fun eq => lb (eq ▸ la)
    simp [List.getElem?_eq_none la, List.getElem?_eq_getElem inside, diff]
  · have inside : cap < a.length := by omega
    simp [List.getElem?_eq_getElem inside, la]
  · have inside : cap < a.length := by omega
    simp [List.getElem?_eq_getElem inside, la]

theorem equal_eq (cap : Nat) (a b : Bytes) (fits : b.length ≤ cap) :
    equal cap a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  rw [equal_iff, beq_iff_eq]
  constructor
  · exact And.left
  · rintro rfl; exact ⟨rfl, fits⟩

/-- The committed script has two framing bytes and a 32-byte root.
All witnesses use this same precompiled instruction tree. -/
def commitmentBody := body 34

def commitment (a b : Bytes) := (run commitmentBody (input 34 a b)).isSome

end RegScript.NanoBase.Auth.Buffer
