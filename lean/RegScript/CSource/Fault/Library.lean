import RegScript.CSource.Fault.Values

namespace RegScript.CSource.Fault

/-- A successful allocator supplies a fresh, suitably aligned heap
block and preserves all prior storage. A null result models denial.
The external call itself fails to step if the oracle returns none. -/
structure Library (σ : Type) where
  allocate : Nat → State σ → Option (Ptr × State σ)

namespace Library
variable {σ : Type} (lib : Library σ)

private def size (n : Int) : Option Nat := do
  guard (0 ≤ n ∧ n < 2^64)
  return n.toNat

private def alloc (n : Nat) (zero : Bool) (s : State σ) : Option (Value × State σ) := do
  -- calloc product overflow is allocation failure, not wrapped size.
  if n ≥ 2^64 then return (.ptr none, s)
  let (p,t) ← lib.allocate n s
  let some a := p | return (.ptr none, {s with env := t.env})
  let block := a.ptr.block
  guard (!s.memory.live block && t.memory.heap block && t.memory.valid p)
  guard (a.ptr.offset = 0 ∧ a.limit = n ∧ t.memory.capacity block = n ∧ a.arrayId = 0)
  if zero then return (.ptr p, {t with memory := ← t.memory.memset p 0 n})
  return (.ptr p, t)

/-- External functions called by the release. Even a zero-length
library call checks its pointer arguments. memcmp exposes only the
sign, which suffices for the release's equality tests. -/
def call (name : String) (args : List Value) (s : State σ) : Option (Value × State σ) := do
  match name, args with
  | "memcpy", [.ptr d,.ptr p,.num n] =>
    return (.ptr d, {s with memory := ← s.memory.memcpy d p (← size n)})
  | "memmove", [.ptr d,.ptr p,.num n] =>
    return (.ptr d, {s with memory := ← s.memory.memmove d p (← size n)})
  | "memset", [.ptr d,.num b,.num n] =>
    let byte := UInt8.ofNat (b % 256).toNat
    return (.ptr d, {s with memory := ← s.memory.memset d byte (← size n)})
  | "memcmp", [.ptr a,.ptr b,.num n] =>
    let ord ← s.memory.memcmp a b (← size n)
    let sign : Int := match ord with | .lt => -1 | .eq => 0 | .gt => 1
    return (.num sign, s)
  | "malloc", [.num n] => lib.alloc (← size n) false s
  | "calloc", [.num k,.num n] => lib.alloc ((← size k) * (← size n)) true s
  | "free", [.ptr p] => return (.void, {s with memory := ← s.memory.free p})
  | "__builtin_clz", [.num x] => return (.num (← Integer.clz x), s)
  | _, _ => none

private theorem checkedSize {α β : Type} (n : Int) (op : Nat → Option α) (out : α → β) :
    ((do let x ← op (← size n); return out x) : Option β).isSome ↔
      (0 ≤ n ∧ n < 2^64) ∧ (op n.toNat).isSome := by
  by_cases h : 0 ≤ n ∧ n < 2^64
  · simp only [size,guard,h,↓reduceIte,pure,bind,Option.bind_some,true_and]
    cases op n.toNat <;> rfl
  · simp only [size,guard,h,↓reduceIte,failure,bind,Option.bind_none,false_and]
    simp

variable (s : State σ)

theorem memcpy_iff (d p : Address) (n : Int) :
    (lib.call "memcpy" [.ptr (some d),.ptr (some p),.num n] s).isSome ↔
      (0 ≤ n ∧ n < 2^64) ∧ CellWrite.Apart d.ptr n.toNat p.ptr n.toNat ∧
        s.memory.canWrite (some d) n.toNat 1 ∧ s.memory.readable (some p) n.toNat 1 := by
  rw [← s.memory.memcpy_iff]
  exact checkedSize n (s.memory.memcpy (some d) (some p))
    (fun m => (Value.ptr (some d), {s with memory := m}))

theorem memmove_iff (d p : Address) (n : Int) :
    (lib.call "memmove" [.ptr (some d),.ptr (some p),.num n] s).isSome ↔
      (0 ≤ n ∧ n < 2^64) ∧ s.memory.canWrite (some d) n.toNat 1 ∧
        s.memory.readable (some p) n.toNat 1 := by
  rw [← s.memory.memmove_iff]
  exact checkedSize n (s.memory.memmove (some d) (some p))
    (fun m => (Value.ptr (some d), {s with memory := m}))

theorem memset_iff (d : Address) (b n : Int) :
    (lib.call "memset" [.ptr (some d),.num b,.num n] s).isSome ↔
      (0 ≤ n ∧ n < 2^64) ∧ s.memory.canWrite (some d) n.toNat 1 := by
  let b' := UInt8.ofNat (b % 256).toNat
  rw [← s.memory.memset_iff d b']
  exact checkedSize n (s.memory.memset (some d) b')
    (fun m => (Value.ptr (some d), {s with memory := m}))

theorem memcmp_iff (a b : Address) (n : Int) :
    (lib.call "memcmp" [.ptr (some a),.ptr (some b),.num n] s).isSome ↔
      (0 ≤ n ∧ n < 2^64) ∧ s.memory.readable (some a) n.toNat 1 ∧
        s.memory.readable (some b) n.toNat 1 := by
  rw [← s.memory.memcmp_iff]
  exact checkedSize n (s.memory.memcmp (some a) (some b))
    (fun ord => (Value.num (match ord with | .lt => -1 | .eq => 0 | .gt => 1), s))

theorem free_iff (p : Ptr) :
    (lib.call "free" [.ptr p] s).isSome ↔ (s.memory.free p).isSome := by
  simp only [call]
  cases s.memory.free p <;> rfl

theorem clz_iff (x : Int) :
    (lib.call "__builtin_clz" [.num x] s).isSome ↔ 0 < x ∧ x < 2^32 := by
  rw [← Integer.clz_iff]
  simp only [call]
  cases Integer.clz x <;> rfl

theorem calloc_overflow {k n : Int} (ks : 0 ≤ k ∧ k < 2^64)
    (ns : 0 ≤ n ∧ n < 2^64) (wide : 2^64 ≤ k.toNat * n.toNat) :
    lib.call "calloc" [.num k,.num n] s = some (.ptr none,s) := by
  simp only [call,size,guard,ks,ns,true_and,↓reduceIte,pure,bind,Option.bind_some,alloc,ge_iff_le,wide]

theorem null_zero (p : Ptr) :
    lib.call "memcpy" [.ptr none,.ptr p,.num 0] s = none ∧
    lib.call "memmove" [.ptr none,.ptr p,.num 0] s = none ∧
    lib.call "memset" [.ptr none,.num 0,.num 0] s = none ∧
    lib.call "memcmp" [.ptr none,.ptr p,.num 0] s = none ∧
    lib.call "free" [.ptr none] s = some (.void,s) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem calloc_zeroed {k n : Int} {a : Address} {t : State σ}
    (ok : lib.call "calloc" [.num k,.num n] s = some (.ptr (some a),t)) :
    ∀ i < k.toNat * n.toNat,
      t.memory.byte (a.ptr.add i) = 0 ∧ t.memory.initialized (a.ptr.add i) := by
  simp only [call,size,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,⟨_,_,hk⟩,_,⟨_,_,hn⟩,ok⟩ := ok
  cases hk
  cases hn
  simp only [alloc,bind,↓reduceIte] at ok
  split at ok
  · cases ok
  obtain ⟨⟨p,q⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases p with
  | none => cases ok
  | some base =>
    simp only [Memory.memset,Option.bind_some,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,_,_,_,⟨_,_,eq⟩,last⟩ := ok
    cases eq
    cases last
    intro i hi
    have inside : decide ((a.ptr.add i).block = a.ptr.block ∧
        a.ptr.offset ≤ (a.ptr.add i).offset ∧
        (a.ptr.add i).offset < a.ptr.offset + k.toNat * n.toNat) = true := by
      simp [CellWrite.Pointer.add,hi]
    exact ⟨if_pos inside,Bool.or_eq_true_iff.mpr (.inl inside)⟩

end Library
end RegScript.CSource.Fault
