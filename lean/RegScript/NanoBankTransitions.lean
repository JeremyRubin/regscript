import RegScript.NanoBankCodec

namespace RegScript.NanoBase.BankProgram
open Compile

private def occupied (row : Fin (bits b) → Bool) := row ⟨0, by unfold bits; omega⟩

def observeRows (rs : List (Fin (bits b) → Bool)) : List Bytes :=
  ((rs.takeWhile occupied).map (decodeRow b)).reverse

def observe (f : Frame (rows c * bits b)) := observeRows ((slots c).map (view f))

private theorem initialRows (n b : Nat) (v : Bytes) (xs : List Bytes) (idx : UInt64) (room : xs.length ≤ n) :
    (slots n).map (view (initial n b v xs idx)) =
      xs.map (encodeValue b) ++ List.replicate (n-xs.length) (fun _ => false) := by
  apply List.ext_getElem
  · simp [slots]; omega
  · intro i h _
    have valid : i < n := by simpa [slots] using h
    let r : Fin n := ⟨i,valid⟩
    have cell := readSlot n b xs v idx r
    simp only [slots, List.getElem_map, List.getElem_finRange]
    change view (initial n b v xs idx) (slot r) = _
    rw [cell, List.getElem_append]
    by_cases present : i < xs.length
    · simp [r, present]
    · simp [r, present]

private theorem decodedLive (xs : List Bytes) (b : Nat) (sizes : ∀ v ∈ xs, v.length ≤ b ∧ v.length ≤ 520) :
    (xs.map (encodeValue b)).map (decodeRow b) = xs := by
  rw [List.map_map]
  apply List.map_congr_left (f := _) (g := id) (l := xs) (by
    intro v mem
    exact decode_encode _ _ (sizes v mem).1 (sizes v mem).2) |>.trans
  simp

private theorem initialObs (n b : Nat) (v : Bytes) (xs : List Bytes) (idx : UInt64) (room : xs.length ≤ n)
    (sizes : ∀ k ∈ xs, k.length ≤ b ∧ k.length ≤ 520) :
    observe (initial n b v xs idx) = xs.reverse := by
  unfold observe observeRows
  rw [initialRows _ _ _ _ _ room, List.takeWhile_append_of_pos]
  · simp only [List.takeWhile_replicate, occupied, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [decodedLive xs b sizes]
  · intro row mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
    simp [occupied, encodeValue, (sizes x hx).2]

private theorem observeTake (xs : List (Fin (bits b) → Bool)) (n : Nat) :
    observeRows (xs.take n) = (observeRows xs).drop ((observeRows xs).length-n) := by
  simp only [observeRows, ←List.take_takeWhile, List.map_take, List.reverse_take,
    List.length_reverse, List.length_map]

private theorem observeCons (v : Bytes) (xs : List (Fin (bits b) → Bool)) (fit : v.length ≤ b)
    (bound : v.length ≤ 520) :
    observeRows (encodeValue b v::xs) = observeRows xs ++ [v] := by
  simp [observeRows, occupied, encodeValue, bound,
    show decodeRow b (encodeValue b v) = v from decode_encode _ _ fit bound]

private def scalarPush (s : BankStorage.Shape) (ow : Bool) (v : Bytes) (xs : List Bytes) :=
  let f := initial s.capacity s.width v xs.reverse 0
  (run (compile s.capacity s.width s.isVariable [.push ow]) f).map observe

private theorem lastSlot (c : Nat) (pos : 0 < c) :
    (slots c).getLast? = some (slot ⟨c-1,by omega⟩) := by
  simp [slots, List.getLast?_eq_getElem?, show c-1<c by omega]

private theorem lastLive_initial (s : BankStorage.Shape) (v : Bytes) (xs : List Bytes) (pos : 0 < s.capacity)
    (room : xs.length ≤ s.capacity) (sizes : ∀ x ∈ xs, x.length ≤ 520) :
    let id : Fin s.capacity := ⟨s.capacity-1, by omega⟩
    occupied (view (initial s.capacity s.width v xs.reverse 0) (slot id)) = decide (xs.length = s.capacity) := by
  simp only [readSlot]
  by_cases full : xs.length = s.capacity
  · have h : s.capacity-1 < xs.reverse.length := by simp; omega
    rw [List.getElem?_eq_getElem h]; simp [full, occupied, encodeValue]; exact sizes _ (List.getElem_mem _)
  · have h : xs.reverse.length ≤ s.capacity-1 := by simp; omega
    rw [List.getElem?_eq_none h]; simp [full, occupied]

theorem scalarPush_eq (s : BankStorage.Shape) (ow : Bool) (v : Bytes) (xs : List Bytes)
    (pos : s.capacity > 0) (bounded : s.width ≤ 520) (room : xs.length ≤ s.capacity)
    (sizes : ∀ x ∈ xs, x.length ≤ s.width) :
    scalarPush s ow v xs = BankStorage.push s ow v xs := by
  let f := initial s.capacity s.width v xs.reverse 0
  let last := slot (⟨s.capacity-1, by omega⟩ : Fin s.capacity)
  have lastLoc := lastSlot _ pos
  have final : view f last (live (b := s.width) last).2 = decide (xs.length = s.capacity) :=
    lastLive_initial _ _ _ pos room fun x h => Nat.le_trans (sizes x h) bounded
  have input : view f (inp s.capacity) = encodeValue s.width v := input_initial ..
  have started : observe f = xs := by
    rw [show f = _ from rfl, initialObs]
    · simp
    · simpa using room
    · intro x hx; have h := sizes x (List.mem_reverse.mp hx); exact ⟨h, Nat.le_trans h bounded⟩
  change ((run (compile _ _ _ [.push ow]) f).map _) = _
  rw [compile_eq]; simp only [List.foldlM_cons, List.foldlM_nil]
  rw [push_frame _ _ _ last lastLoc, final]
  have liveInput : view f (inp s.capacity) (live (b := s.width) last).2 = decide (v.length ≤ 520) := by rw [input]; rfl
  rw [liveInput, length_field, input]
  by_cases bound : v.length ≤ 520
  · rw [encodedLength _ _ bound]
    have gate : (decide (v.length ≤ 520) && (ow || !decide (xs.length = s.capacity)) &&
        (if s.isVariable then decide (v.length ≤ s.width) else decide (v.length = s.width))) =
        (s.accepts v && (ow || xs.length < s.capacity)) := by
      by_cases full : xs.length = s.capacity <;> by_cases equal : v.length = s.width <;>
        cases ow <;> cases flag : s.isVariable <;>
        simp [BankStorage.Shape.accepts, flag, bounded, bound, full, equal, beq_eq_false_iff_ne,
          show (xs.length < s.capacity) ↔ ¬xs.length = s.capacity by omega]
    rw [gate]
    by_cases accepted : (s.accepts v && (ow || xs.length < s.capacity)) = true
    · have fits : v.length ≤ s.width := by
        have h := (Bool.and_eq_true_iff.mp accepted).1
        simpa [BankStorage.Shape.accepts] using (Bool.and_eq_true_iff.mp h).1
      obtain ⟨g, ok, moved, _⟩ := insertRows_eq (inp _) (slots _) f (inputDistinct _)
      simp only [accepted, ↓reduceIte, ok, bind, pure, Option.bind_some, Option.map_some]
      unfold BankStorage.push
      simp only [accepted, guard, ↓reduceIte, pure, bind, Option.bind_some, Option.some.injEq]
      change observeRows ((slots s.capacity).map (view g)) = _
      rw [moved, show (slots s.capacity).length = s.capacity by simp [slots], input,
        observeTake, observeCons v _ fits bound]
      change (observe f ++ [v]).drop ((observe f ++ [v]).length - s.capacity) = _
      rw [started]; by_cases space : xs.length < s.capacity
      · simp [space, show xs.length+1-s.capacity = 0 by omega]
      · have full : xs.length = s.capacity := by omega
        simp [full, List.drop_append, show 1-s.capacity = 0 by omega]
    · simp [accepted, BankStorage.push, guard, failure]
  · have fail : s.accepts v = false := by simp [BankStorage.Shape.accepts, show ¬v.length ≤ s.width by omega]
    simp [bound, fail, BankStorage.push, guard, failure]

def push (s : BankStorage.Shape) (ow : Bool) (v : Bytes) (xs : List Bytes) :=
  if 0 < s.capacity ∧ s.width ≤ 520 ∧ xs.length ≤ s.capacity ∧ xs.all (fun x => x.length ≤ s.width)
  then scalarPush s ow v xs else Bank.push s ow v xs

theorem push_eq : push = BankStorage.push := by
  funext s ow v xs
  unfold push
  split
  · rename_i h
    exact scalarPush_eq _ _ _ _ h.1 h.2.1 h.2.2.1 (fun x hx => of_decide_eq_true (List.all_eq_true.mp h.2.2.2 x hx))
  · rw [Bank.push_eq]

@[csimp] theorem push_packed : push = Bank.push := push_eq.trans Bank.push_eq.symm

/-- Remove the first live value in the supplied physical order. The
caller chooses the orientation at the codec boundary for either end.
The frame supplies both the result and every remaining slot. -/
private def popFirst (xs : List Bytes) : Option (Bytes × List Bytes) :=
  let c := xs.length
  let f := initial c 520 [] xs 0
  (run (compile c 520 true [.pop false]) f).map fun g =>
    (decodeRow 520 (view g (out c)), (observe g).reverse)

private theorem popFirst_eq (xs : List Bytes) (sized : ∀ x ∈ xs, x.length ≤ 520) :
    popFirst xs = xs.head?.map (·, xs.drop 1) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    let c := (x::xs).length
    let f := initial c 520 [] (x::xs) 0
    change ((run (compile c 520 true [.pop false]) f).map _) = some (x,xs)
    rw [compile_eq]; simp only [List.foldlM_cons, List.foldlM_nil]
    have init : (slots c).map (view f) = (x::xs).map (encodeValue 520) := by
      simpa [c, f] using initialRows c 520 [] (x::xs) 0 (Nat.le_refl _)
    have outNot : out c ∉ slots c := by
      intro h
      obtain ⟨r,_,eq⟩ := List.mem_map.mp h
      have e := congrArg Fin.val eq; simp [slot, out] at e; omega
    have unique := (List.nodup_cons.mp (inputDistinct c)).2
    cases wire : slots c with
    | nil => simp [wire] at init
    | cons first tail =>
      rw [newest_frame _ _ _ wire]
      rw [wire] at init outNot unique
      simp only [List.map_cons, List.cons.injEq] at init
      have sizedX := sized x (by simp)
      have on : view f first (live (b := 520) first).2 = true := by
        rw [init.1]; simp [live, encodeValue, sizedX]
      let mid := writeRow f (out c) (view f first)
      obtain ⟨g, executed, moved, kept⟩ := removeRows_eq first tail mid unique
      rw [if_pos on, executed]
      change some (decodeRow 520 (view g (out c)), (observe g).reverse) = _
      rw [kept _ outNot, read_write, if_pos rfl, init.1, decode_encode _ _ sizedX sizedX]
      have tailData : tail.map (view mid) = xs.map (encodeValue 520) := by
        rw [←init.2]; apply List.map_congr_left
        intro r h; simp [mid, read_write, show r ≠ out c by intro e; subst r; simp_all]
      rw [tailData] at moved
      unfold observe observeRows
      rw [wire, moved, List.takeWhile_append_of_pos]
      · have intact : ∀ y ∈ xs, y.length ≤ 520 ∧ y.length ≤ 520 := by
          intro y hy; have sy := sized y (by simp [hy]); exact ⟨sy,sy⟩
        simp [occupied, decodedLive xs 520 intact]
      · intro r hr; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
        simp [encodeValue, occupied, sized y (by simp [hy])]

def scalarPop (xs : List Bytes) (front : Bool) : Option (Bytes × List Bytes) :=
  if front then popFirst xs else (popFirst xs.reverse).map fun (v,rest) => (v,rest.reverse)

theorem scalarPop_eq (xs : List Bytes) (front : Bool) (sizes : ∀ x ∈ xs, x.length ≤ 520) :
    scalarPop xs front = BankStorage.pop xs front := by
  cases front with
  | true => exact popFirst_eq xs sizes
  | false =>
    have sizeRev : ∀ x ∈ xs.reverse, x.length ≤ 520 := fun x hx => sizes x (List.mem_reverse.mp hx)
    simp [scalarPop, popFirst_eq xs.reverse sizeRev, BankStorage.pop, List.dropLast_eq_take, Function.comp_def]

def pop (xs : List Bytes) (front : Bool) :=
  if xs.all (fun x => x.length ≤ 520) then scalarPop xs front else Bank.pop xs front

theorem pop_eq : pop = BankStorage.pop := by
  funext xs front
  unfold pop
  split
  · rename_i ok; exact scalarPop_eq _ _ (fun x hx => of_decide_eq_true (List.all_eq_true.mp ok x hx))
  · rw [Bank.pop_eq]

@[csimp] theorem pop_packed : pop = Bank.pop := pop_eq.trans Bank.pop_eq.symm

/-- Count the consecutive live slots and read the unsigned count from the
output row. The payload pins are immaterial for this instruction. -/
def scalarCount (xs : List Bytes) : Nat :=
  let c := xs.length
  let f := initial c 0 [] xs 0
  ((run (compile c 0 true [.count]) f).map fun g => field (view g (out c)) 0 64).getD 0

theorem scalarCount_eq (xs : List Bytes) (bounded : xs.length < 2^64)
    (sizes : ∀ x ∈ xs, x.length ≤ 520) : scalarCount xs = xs.length := by
  let c := xs.length
  let f := initial c 0 [] xs 0
  have allLive : ∀ r ∈ slots c, view f r (live (b := 0) r).2 = true := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    have h : i.val < xs.length := i.isLt
    simp [f, readSlot, List.getElem?_eq_getElem h, live, encodeValue, sizes _ (List.getElem_mem _)]
  have liveRows := List.takeWhile_append_of_pos (p := fun r => view f r (live (b := 0) r).2) (l₂ := []) allLive
  simp only [List.append_nil, List.takeWhile_nil] at liveRows
  change ((run (compile c 0 true [.count]) f).map _).getD 0 = _
  rw [compile_eq]; simp only [List.foldlM_cons, List.foldlM_nil]
  rw [count_frame f, liveRows, show (slots c).length = xs.length by simp [slots, c]]
  simp only [eval, bind, pure, Option.bind_some, Option.map_some, Option.getD_some, view_pack]
  change field (fun i => if out c = out c then (BitVec.ofNat (bits 0) xs.length).getLsbD i.val
      else view f (out c) i) 0 64 = xs.length
  rw [field_eq _ _ _ xs.length, Nat.mod_eq_of_lt bounded]
  intro i hi
  have bits0 : bits 0 = 64 := rfl
  simp only [Nat.zero_add, bits0, hi, dite_true, ite_true, BitVec.getLsbD_ofNat, decide_true, Bool.true_and]

def count (xs : List Bytes) : Nat :=
  if xs.length < 2^64 ∧ xs.all (fun x => x.length ≤ 520) then scalarCount xs else xs.length

theorem count_eq : count = List.length (α := Bytes) := by
  funext xs
  unfold count
  split
  · rename_i h
    exact scalarCount_eq xs h.1 fun x hx => of_decide_eq_true (List.all_eq_true.mp h.2 x hx)
  · rfl

private def packedCount (xs : List Bytes) := xs.length

@[csimp] theorem count_packed : count = packedCount := count_eq

end RegScript.NanoBase.BankProgram
