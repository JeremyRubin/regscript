import RegScript.RV64

/-! Discharge the response side of a byte proof against ordinary
little-endian RAM. Addresses are byte offsets. Accessibility, alignment,
and separation from the linked code remain caller obligations. -/
namespace RegScript.RV64

abbrev RAM := Nat → UInt8

def readLE (mem : RAM) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => (mem a).toNat + 256 * readLE mem n (a+1)

theorem read_fits (m : RAM) (n a : Nat) : readLE m n a < 256^n := by
  induction n generalizing a with
  | zero => simp [readLE]
  | succ n ih =>
    have lower := ih (a+1)
    have := (m a).toNat_lt
    rw [readLE, Nat.pow_succ]
    omega

def storeLE (mem : RAM) : Nat → Nat → Nat → RAM
  | 0, _, _ => mem
  | n+1, a, v => fun p =>
    if p = a then v.toUInt8 else storeLE mem n (a+1) (v/256) p

/-- Execute the requests without a transcript. Each load uses the RAM
left by all preceding stores. Both normal return and transfer are final. -/
def Trace.drive : Trace → RAM → Trace × RAM
  | .read n a k, mem => (k (readLE mem n a)).drive mem
  | .write n a v t, mem => t.drive (storeLE mem n a v)
  | t, mem => (t, mem)

/-- The response obligation for a trace proof. In particular, two loads
of the same byte cannot be given different answers without a store. -/
def consistent : List Event → RAM → Prop
  | [], _ => True
  | .read n a v :: es, mem => readLE mem n a = v ∧ consistent es mem
  | .write n a v :: es, mem => consistent es (storeLE mem n a v)

def applyStores : List Event → RAM → RAM
  | [], mem => mem
  | .read _ _ _ :: es, mem => applyStores es mem
  | .write n a v :: es, mem => applyStores es (storeLE mem n a v)

theorem consistent_append (xs ys : List Event) (mem : RAM) :
    consistent (xs ++ ys) mem ↔ consistent xs mem ∧ consistent ys (applyStores xs mem) := by
  induction xs generalizing mem with
  | nil => simp [consistent, applyStores]
  | cons x xs ih => cases x <;> simp [consistent, applyStores, ih, and_assoc]

theorem stores_append (xs ys : List Event) (mem : RAM) :
    applyStores (xs ++ ys) mem = applyStores ys (applyStores xs mem) := by
  induction xs generalizing mem with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [applyStores, ih]

theorem reaches_drive {t : Trace} {events : List Event} {mem : RAM} {finish : Trace → Prop}
    (proof : t.reaches events finish) (reads : consistent events mem) :
    finish (t.drive mem).1 ∧ (t.drive mem).2 = applyStores events mem := by
  induction events generalizing t mem with
  | nil =>
    cases t <;> simp only [Trace.reaches] at proof <;>
      first | contradiction | exact ⟨proof, rfl⟩
  | cons e es ih =>
    cases e <;> cases t <;> simp only [Trace.reaches] at proof <;> try contradiction
    · obtain ⟨rfl, rfl, _, rest⟩ := proof
      obtain ⟨value, ok⟩ := reads
      rw [Trace.drive, value]
      exact ih rest ok
    · obtain ⟨rfl, rfl, rfl, rest⟩ := proof
      exact ih rest reads

theorem matches_drive {t : Trace} {events : List Event} {mem : RAM} {v : Nat}
    (proof : t.matches events v) (reads : consistent events mem) :
    t.drive mem = (.ret v, applyStores events mem) := by
  obtain ⟨result, stores⟩ := reaches_drive proof reads
  apply Prod.ext _ stores
  generalize (t.drive mem).1 = exit at *
  cases exit <;> first | contradiction | exact congrArg Trace.ret result

theorem store_outside (mem : RAM) (n a v p : Nat) (h : p < a ∨ a + n ≤ p) :
    storeLE mem n a v p = mem p := by
  induction n generalizing a v with
  | zero => rfl
  | succ n ih =>
    simp only [storeLE, if_neg (show p ≠ a by omega)]
    exact ih _ _ (by omega)

def untouched (p : Nat) : Event → Prop
  | .read .. => True
  | .write n a _ => p < a ∨ a + n ≤ p

theorem drive_outside {t : Trace} {events : List Event} {mem : RAM} {finish : Trace → Prop}
    (proof : t.reaches events finish) (reads : consistent events mem) (p : Nat)
    (outside : ∀ e ∈ events, untouched p e) : (t.drive mem).2 p = mem p := by
  rw [(reaches_drive proof reads).2]
  clear proof reads
  induction events generalizing mem with
  | nil => rfl
  | cons e es ih =>
    rw [List.forall_mem_cons] at outside
    cases e with
    | read => exact ih outside.2
    | write =>
      rw [applyStores, ih outside.2]
      exact store_outside _ _ _ _ _ outside.1

theorem read_same {mem other : RAM} (n a : Nat)
    (eq : ∀ p, a ≤ p → p < a+n → mem p = other p) :
    readLE mem n a = readLE other n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, eq a (by omega) (by omega), ih _ (fun p lo hi => eq p (by omega) (by omega))]

theorem read_store (mem : RAM) (n a v : Nat) (fits : v < 256^n) :
    readLE (storeLE mem n a v) n a = v := by
  induction n generalizing a v with
  | zero => simp only [readLE]; simp at fits; omega
  | succ n ih =>
    rw [Nat.pow_succ] at fits
    rw [readLE, read_same (other := storeLE mem n (a+1) (v/256)) n (a+1)
      (fun p lo _ => by simp only [storeLE, if_neg (show p ≠ a by omega)])]
    rw [ih _ _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr fits)]
    simp only [storeLE, if_true]
    exact Nat.mod_add_div v 256

end RegScript.RV64
