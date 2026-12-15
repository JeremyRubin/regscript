import RegScript.NanoBankTransitions
import RegScript.ReleaseMachine

namespace RegScript.NanoBase.BankArena
open Compile BankProgram
abbrev Record := ReleaseMachine.Bank

/-- One table row contains the shape and complete bounded slot frame. -/
def width (cells : Nat) := rows cells * bits 520

private def header (shape : BankStorage.Shape) : Fin (bits 520) → Bool := fun i =>
  if i.val < 64 then shape.width.testBit i
  else if i.val < 128 then shape.capacity.testBit (i.val-64)
  else shape.isVariable

def encode (cells : Nat) (v : Record) : Fin (width cells) → Bool :=
  writeRow (initial cells 520 [] v.values.reverse 0) (inp cells) (header v.shape)

def decode (cells : Nat) (f : Fin (width cells) → Bool) : Record :=
  let h := view f (inp cells)
  ⟨⟨field h 0 64, field h 64 64, h ⟨128,by decide⟩⟩, observe f⟩

def valid (v : Record) := v.shape.width < 2^64 && v.shape.capacity < 2^64 &&
  v.values.all (fun x => x.length ≤ 520)

theorem decode_encode (cells : Nat) (v : Record) (fits : v.values.length ≤ cells)
    (ok : valid v) : decode cells (encode cells v) = v := by
  obtain ⟨both, contents⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨w, cap⟩ := Bool.and_eq_true_iff.mp both
  have e1 : field (header v.shape) 0 64 = v.shape.width := by
    rw [field_eq _ _ _ v.shape.width, Nat.mod_eq_of_lt (of_decide_eq_true w)]
    intro i hi
    simp [header, hi, show i < bits 520 by unfold bits; omega]
  have e2 : field (header v.shape) 64 64 = v.shape.capacity := by
    rw [field_eq _ _ _ v.shape.capacity, Nat.mod_eq_of_lt (of_decide_eq_true cap)]
    intro i hi
    simp [header, show 64+i < bits 520 by unfold bits; omega, show 64+i < 128 by omega, show ¬64+i < 64 by omega]
  have stable : (slots cells).map (view (encode cells v)) =
      (slots cells).map (view (initial cells 520 [] v.values.reverse 0)) := by
    apply List.map_congr_left
    intro row hr
    have sep : row ≠ inp cells := by
      intro eq; subst row; exact (List.nodup_cons.mp (inputDistinct cells)).1 hr
    simp [encode, read_write, sep]
  have vals : observe (encode cells v) = v.values := by
    unfold observe; rw [stable]
    rw [←observe, initialObs]
    · simp
    · simpa using fits
    · intro x hx
      have h : x.length ≤ 520 := of_decide_eq_true (List.all_eq_true.mp contents x (List.mem_reverse.mp hx))
      exact ⟨h,h⟩
  have row : view (encode cells v) (inp cells) = header v.shape := by simp [encode, read_write]
  simp only [decode, row, e1, e2]
  change ⟨⟨v.shape.width, v.shape.capacity, v.shape.isVariable⟩, observe (encode cells v)⟩ = v
  rw [vals]

private theorem wide (k : Nat) : 64 ≤ width k := by
  change 64 ≤ (3+k)*4171
  omega

def table (c k : Nat) (id : UInt64) (source : Fin (width k) → Bool)
    (entry : Fin c → Fin (width k) → Bool) : Frame (rows c * width k) := pack fun r j =>
  if r = inp c then source j else if r = age c then id.toNat.testBit j.val
  else if h : 3 ≤ r.val then entry ⟨r.val-3,by have := r.isLt; unfold rows at this; omega⟩ j else false

private theorem table_input (id : UInt64) (src cells) : view (table c k id src cells) (inp c) = src := by
  funext j; simp [table, view_pack]

private theorem table_slot (id : UInt64) (src cells) (i : Fin c) :
    view (table c k id src cells) (slot i) = cells i := by
  funext j
  have sep (x : Fin (rows c)) (small : x.val < 3) : slot i ≠ x := by
    intro e; have := congrArg Fin.val e; simp [slot] at this; omega
  simp only [table, view_pack, if_neg (sep (inp c) (by change 0 < 3; decide)), if_neg (sep (age c) (by change 2 < 3; decide))]
  simp [slot]

private def pins (c k : Nat) := (List.finRange 64).reverse.map fun i =>
  wire (age c) (⟨i.val, Nat.lt_of_lt_of_le i.isLt (wide k)⟩ : Fin (width k))

private theorem table_address (id : UInt64) (src cells) :
    address (pins c k) 0 (table c k id src cells) = id.toNat := by
  have same : (List.finRange 64).reverse.map Fin.val = (List.range 64).reverse := by decide +kernel
  have num := readRange id.toNat 64 0
  rw [←same, List.foldl_map] at num
  have sel (i : Fin 64) : table c k id src cells (wire (age c) ⟨i.val, Nat.lt_of_lt_of_le i.isLt (wide k)⟩) =
      id.toNat.testBit i.val := by
    change view (table c k id src cells) (age c) _ = _
    simp [table, view_pack, age, inp]
  simp only [address, pins, List.foldl_map, sel]
  simpa [Nat.mod_eq_of_lt id.toNat_lt] using num

/-- The same pinned address dispatches a complete row load or store. -/
def access (write : Bool) (c k : Nat) : Body (rows c * width k) :=
  selectRows c (fun id => if h : id < c then
    let r := slot ⟨id,h⟩
    lower (if write then .set r (.copy (inp c)) else .set (out c) (.copy r))
    else .reject) (pins c k) 0

private theorem access_eq (write : Bool) (id : UInt64) (src cells) :
    let f := table c k id src cells
    run (access write c k) f = if h : id.toNat < c then
      let i : Fin c := ⟨id.toNat,h⟩
      some (if write then writeRow f (slot i) src else writeRow f (out c) (cells i)) else none := by
  simp only [access, selectRows_eq, table_address]
  split <;> rename_i h
  · cases write <;> simp [lower_correct, copy_eq, table_input, table_slot]
  · simp

private def capacity : List Record → Nat
  | [] => 0
  | x::xs => max x.values.length (capacity xs)

private theorem fits (x : Record) (xs : List Record) (mem : x ∈ xs) : x.values.length ≤ capacity xs := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | younger
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih younger) (Nat.le_max_right ..)

def scalarRead (xs : List Record) (id : UInt64) : Option Record :=
  let c := xs.length
  let k := capacity xs
  let f := table c k id (fun _ => false) (fun i => encode k xs[i.val])
  (run (access false c k) f).map fun g => decode k (view g (out c))

theorem scalarRead_eq (xs : List Record) (id : UInt64) (ok : xs.all valid) :
    scalarRead xs id = xs[id.toNat]? := by
  let c := xs.length
  let k := capacity xs
  let f := table c k id (fun _ => false) (fun i => encode k xs[i.val])
  change ((run (access false c k) f).map (fun g => decode k (view g (out c)))) = _
  rw [access_eq]
  by_cases h : id.toNat < c
  · simp only [h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, Option.map_some, read_write]
    rw [List.getElem?_eq_getElem h, decode_encode _ _ (fits _ xs (List.getElem_mem _))
      (List.all_eq_true.mp ok _ (List.getElem_mem _))]
  · simp [h, List.getElem?_eq_none (Nat.le_of_not_gt h)]

def scalarWrite (xs : List Record) (id : UInt64) (v : Record) : Option (List Record) :=
  let c := xs.length
  let k := max v.values.length (capacity xs)
  let f := table c k id (encode k v) (fun i => encode k xs[i.val])
  (run (access true c k) f).map fun g => List.ofFn fun i : Fin c => decode k (view g (slot i))

theorem scalarWrite_eq (xs : List Record) (id : UInt64) (v : Record) (ok : xs.all valid) (admit : valid v) :
    scalarWrite xs id v = if id.toNat < xs.length then some (xs.set id.toNat v) else none := by
  let c := xs.length
  let k := max v.values.length (capacity xs)
  let f := table c k id (encode k v) (fun i => encode k xs[i.val])
  change ((run (access true c k) f).map (fun g => List.ofFn fun i : Fin c => decode k (view g (slot i)))) = _
  rw [access_eq]
  by_cases h : id.toNat < c
  · have inside : id.toNat < xs.length := h
    simp only [h, inside, ↓reduceDIte, ↓reduceIte, Option.map_some, Option.some.injEq]
    apply List.ext_getElem
    · simp [c]
    · intro j hj _
      have bound : j < c := by simpa using hj
      let r : Fin c := ⟨j,bound⟩
      let addr : Fin c := ⟨id.toNat,h⟩
      simp only [List.getElem_ofFn, List.getElem_set]
      change decode k (view (writeRow f (slot addr) (encode k v)) (slot r)) = _
      rw [read_write]
      by_cases matchId : j = id.toNat
      · have same : r = addr := Fin.ext matchId
        simp [same, matchId]
        exact decode_encode k v (Nat.le_max_left ..) admit
      · have diff : slot r ≠ slot addr := by
          intro eq; have := congrArg Fin.val eq; simp [slot, r, addr] at this; contradiction
        simp only [diff, ↓reduceIte, table_slot, f, Ne.symm matchId]
        exact decode_encode _ _ (Nat.le_trans (fits _ xs (List.getElem_mem _)) (Nat.le_max_right ..))
          (List.all_eq_true.mp ok _ (List.getElem_mem _))
  · simp [h,c] at *

def read (xs : List Record) (id : Nat) :=
  if id < UInt64.size ∧ xs.all valid then scalarRead xs id.toUInt64 else Bank.indexed xs id

theorem read_eq (xs : List Record) (id : Nat) : read xs id = xs[id]? := by
  unfold read
  split
  · rename_i h
    rw [scalarRead_eq _ _ h.2]
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.1]
  · exact Bank.indexed_eq ..

private def packedRead (xs : List Record) (id : Nat) := Bank.indexed xs id

@[csimp] theorem read_packed : read = packedRead := by
  funext xs id; rw [packedRead, read_eq, Bank.indexed_eq]

def write (xs : List Record) (id : Nat) (v : Record) :=
  if id < UInt64.size ∧ xs.all valid ∧ valid v then scalarWrite xs id.toUInt64 v else Bank.store xs id v

theorem write_eq (xs : List Record) (id : Nat) (v : Record) :
    write xs id v = if id < xs.length then some (xs.set id v) else none := by
  unfold write
  split
  · rename_i h
    rw [scalarWrite_eq _ _ _ h.2.1 h.2.2]
    simp [UInt64.toNat_ofNat', Nat.mod_eq_of_lt h.1]
  · exact Bank.store_eq ..

private def packedWrite (xs : List Record) (id : Nat) (v : Record) := Bank.store xs id v

@[csimp] theorem write_packed : write = packedWrite := by
  funext xs id v; rw [packedWrite, write_eq, Bank.store_eq]

end RegScript.NanoBase.BankArena
