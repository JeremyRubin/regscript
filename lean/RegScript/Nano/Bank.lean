import RegScript.Nano.Arithmetic
import RegScript.Nano.Address
import RegScript.BankStorage

namespace RegScript.NanoBase.Bank

/-- Bank addresses are presented most significant bit first. -/
def digits : Nat → Nat → List Bool
  | 0, _ => []
  | width+1, i => digits width (i/2) ++ [decide (i%2 = 1)]

def number (bits : List Bool) (initial : Nat) : Nat :=
  bits.foldl (fun acc bit => 2*acc + bit.toNat) initial

theorem digits_decode (w i : Nat) (fits : i < 2^w) :
    number (digits w i) 0 = i := by
  induction w generalizing i with
  | zero => simp [digits, number]; symm; simpa using fits
  | succ w ih =>
    have small : i/2 < 2^w := by rw [Nat.pow_succ] at fits; omega
    simp only [digits, number, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change 2 * number (digits w (i/2)) 0 + _ = i
    rw [ih _ small]
    by_cases odd : i%2 = 1 <;> simp [odd] <;> omega

/-- Execute address branches once for all the bit lanes of a bank row.
A leaf reads its statically assigned register. A hole rejects. -/
def fetch (rows : Nat → Option α) : List Bool → Nat → Option α
  | [], base => rows base
  | b::bs, base =>
    if b then fetch rows bs (2*base+1) else fetch rows bs (2*base)

theorem fetch_eq (rows : Nat → Option α) (bits : List Bool) (base : Nat) :
    fetch rows bits base = rows (number bits base) := by
  induction bits generalizing base with
  | nil => rfl
  | cons b bits ih => cases b <;> simp [fetch, number, ih]

/-- For each projection of a packed row to a bit, the packed read returns
the bit produced in the output register by the scalar NanoBase body.
This covers empty slots and an output register aliasing an address bit. -/
theorem fetch_lane (registers : List (Fin n)) (s : Frame n)
    (cells : Nat → Option (Fin n)) (rows : Nat → Option α)
    (lane : α → Bool) (dst : Fin n)
    (encoding : ∀ i, (rows i).map lane = (cells i).map s) :
    (fetch rows (registers.map s) 0).map lane =
      (run (loadBit registers cells dst) s).map (fun t => t dst) := by
  rw [fetch_eq, loadBit_eq]
  simp only [number, List.foldl_map]
  change (rows (address registers 0 s)).map lane = _
  rw [encoding]
  cases cells (address registers 0 s) <;> simp

def indexed (xs : List α) (i : Nat) : Option α :=
  if Arithmetic.lt i xs.length then fetch (fun j => xs[j]?) (digits (xs.length.log2+1) i) 0 else none

theorem indexed_eq (xs : List α) (i : Nat) : indexed xs i = xs[i]? := by
  by_cases ok : i < xs.length
  · have fits : i < 2^(xs.length.log2+1) := Nat.lt_trans ok (Nat.lt_log2_self)
    simp [indexed, ok, fetch_eq, digits_decode _ _ fits]
  · simp [indexed, ok]

private def readPacked (data : Array Bytes) (i : Nat) : Bytes :=
  (fetch (fun j => data[j]?) (digits (data.size.log2+1) i) 0).getD []

private theorem readPacked_eq (xs : List Bytes) (i : Nat) (ok : i < xs.length) :
    readPacked xs.toArray i = xs[i] := by
  have bound := Nat.lt_trans ok Nat.lt_log2_self
  simp [readPacked, fetch_eq, digits_decode _ _ bound, ok]

def takeRows (n : Nat) (xs : List Bytes) : List Bytes :=
  let data := xs.toArray
  List.ofFn fun i : Fin (min n xs.length) => readPacked data i.val

theorem takeRows_eq : takeRows = List.take (α := Bytes) := by
  funext n xs
  apply List.ext_getElem
  · simp [takeRows]
  · intro i h _
    have bound : i < xs.length := by simp [takeRows] at h; omega
    simp [takeRows, readPacked_eq _ _ bound]

def dropRows (n : Nat) (xs : List Bytes) : List Bytes :=
  let data := xs.toArray
  List.ofFn fun i : Fin (xs.length-n) => readPacked data (n+i.val)

theorem dropRows_eq : dropRows = List.drop (α := Bytes) := by
  funext n xs
  apply List.ext_getElem
  · simp [dropRows]
  · intro i h _
    have bound : n+i < xs.length := by simp [dropRows] at h; omega
    simp [dropRows, readPacked_eq _ _ bound]

def eraseRow (xs : List Bytes) (i : Nat) := takeRows i xs ++ dropRows (i+1) xs

theorem eraseRow_eq : eraseRow = List.eraseIdx (α := Bytes) := by
  funext xs i
  rw [eraseRow, takeRows_eq, dropRows_eq, List.eraseIdx_eq_take_drop_succ]

def peek (xs : List Bytes) (age : Nat) : Option Bytes :=
  if Arithmetic.lt age xs.length then indexed xs (Arithmetic.sub (Arithmetic.sub xs.length 1) age) else none

theorem peek_eq : peek = BankStorage.peek := by
  funext xs age
  by_cases live : age < xs.length
  · simp [peek, live, indexed_eq, BankStorage.peek, List.getElem_reverse]
  · simp [peek, live, BankStorage.peek]

/-- The same address branches choose the destination of a packed write.
The physical row width is independent of the number of address bits. -/
def scatter (bits : List Bool) (rows : List α) (v : α) :=
  fetch (fun i => if i < rows.length then some (rows.set i v) else none) bits 0

theorem scatter_lane (registers : List (Fin n)) (s : Frame n)
    (cells : Nat → Option (Fin n)) (src : Fin n) :
    fetch (fun i => (cells i).map (fun dst j => if j = dst then s src else s j))
      (registers.map s) 0 = run (storeBit registers cells src) s := by
  rw [fetch_eq, storeBit_eq]
  simp only [number, address, List.foldl_map]

def store (rows : List α) (i : Nat) (v : α) :=
  if Arithmetic.lt i rows.length then scatter (digits (rows.length.log2+1) i) rows v else none

theorem store_eq (rows : List α) (i : Nat) (v : α) :
    store rows i v = if i < rows.length then some (rows.set i v) else none := by
  by_cases ok : i < rows.length
  · have fits := Nat.lt_trans ok Nat.lt_log2_self
    simp [store, ok, scatter, fetch_eq, digits_decode _ _ fits]
  · simp [store, ok]

private def accepts (s : BankStorage.Shape) (v : Bytes) :=
  !Arithmetic.lt s.width v.length && (s.isVariable || !Arithmetic.lt v.length s.width)

private theorem accepts_eq (s : BankStorage.Shape) (v : Bytes) :
    accepts s v = s.accepts v := by
  unfold accepts BankStorage.Shape.accepts
  cases s.isVariable <;> by_cases lo : v.length < s.width <;> by_cases hi : s.width < v.length <;>
    simp [lo, hi, show (v.length ≤ s.width) ↔ ¬s.width < v.length by omega,
      show (v.length = s.width) ↔ ¬v.length < s.width ∧ ¬s.width < v.length by omega,
      beq_iff_eq]

def push (s : BankStorage.Shape) (overwrite : Bool) (v : Bytes) (xs : List Bytes) : Option (List Bytes) := do
  guard (accepts s v && (overwrite || Arithmetic.lt xs.length s.capacity))
  let kept := if Arithmetic.lt xs.length s.capacity then xs else dropRows 1 xs
  store (kept ++ [[]]) kept.length v

private theorem set_last (xs : List α) (a b : α) : (xs ++ [a]).set xs.length b = xs ++ [b] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem push_eq : push = BankStorage.push := by
  funext s ow v xs
  unfold push BankStorage.push
  rw [dropRows_eq, accepts_eq, Arithmetic.lt_eq]
  simp only [decide_eq_true_eq]
  congr 1
  funext _
  rw [store_eq, if_pos (by simp), set_last]
  rfl

def pop (xs : List Bytes) (front : Bool) : Option (Bytes × List Bytes) :=
  if front then (indexed xs 0).map (·, dropRows 1 xs)
  else (indexed xs (xs.length-1)).map (·, takeRows (xs.length-1) xs)

theorem pop_eq : pop = BankStorage.pop := by
  funext xs front
  cases front <;> simp only [pop, dropRows_eq, takeRows_eq, List.dropLast_eq_take, BankStorage.pop, indexed_eq, Bool.false_eq_true,
    ↓reduceIte, List.getLast?_eq_getElem?, List.head?_eq_getElem?]

end RegScript.NanoBase.Bank
