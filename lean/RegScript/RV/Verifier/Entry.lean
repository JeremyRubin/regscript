import RegScript.RV.Verifier.Code
import RegScript.RVFrame

/-! Entry into the shared verify_input body in the release link. -/
namespace RegScript.RV64.Verifier

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- The shared body follows the three exported wrappers. Both direct
transfers below have to land here in the checked image. -/
def inputBase : Nat := 179

def standaloneArgs (r : Registers) : Registers :=
  put (put (put (put r 16 (r 14)) 14 0) 15 0) 6 (address 3)

private theorem forward (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+5) 0 r =
      let s := put (put (put (put r 16 (a.plus (r 14) 0)) 14 (a.plus 0 0)) 15
        (a.plus 0 0)) 6 (auipc (address 3) 0)
      dispatch code.length (jalrTarget (s 6) 704) s (execute a code k) := by rfl

/-- The standalone wrapper sets the physical size and balance pointer to
zero, moves the receipt pointer from a4 to a6, and tail-calls verify_input. -/
theorem standalone (k : Nat) {r : Registers} (out : r 14 < 2^64) :
    linked text (k+5) r = execute rv code k inputBase (standaloneArgs r) := by
  change execute rv code (k+5) 0 r = _
  rw [forward, code_length, show rv.plus (r 14) 0 = r 14 by
    change (r 14 + 0) % 2^64 = _
    exact Nat.mod_eq_of_lt out]
  dsimp only
  rw [show auipc (address 3) 0 = address 3 by decide +kernel]
  change dispatch 12072 (jalrTarget (address 3) 704) (standaloneArgs r) (execute rv code k) = _
  rw [show jalrTarget (address 3) 704 = address inputBase by decide +kernel,
    dispatch, if_neg (by decide), if_pos (by decide)]
  rfl

private theorem clear (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+6) inputBase r =
      if r 16 = 0 then execute a code (k+5) (inputBase+6) r
      else .write 4 (a.plus (r 16) 16) (a.low 0) <|
        .write 4 (a.plus (r 16) 0) (a.low 0) <|
        .write 4 (a.plus (r 16) 4) (a.low 0) <|
        .write 4 (a.plus (r 16) 8) (a.low 0) <|
        .write 4 (a.plus (r 16) 12) (a.low 0) (execute a code k (inputBase+6) r) := by rfl

private theorem resetError (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+4) (inputBase+6) r =
      if r 10 = 0 then execute a code (k+3) (inputBase+100) r else
      let s := put r 17 (a.plus (r 10) 2047)
      .write 4 (a.plus (s 17) 1021) (a.low 0) <|
        if r 11 = 0 then execute a code k (inputBase+100) s else execute a code k (inputBase+10) s := by rfl

private def pointerGate (a : Alu) (k : Nat) (s : Registers) : Trace :=
  if s 5 < s 6 then execute a code (k+3) (inputBase+101) s else
  if s 12 = 0 then execute a code (k+2) (inputBase+101) s else
  .read 8 (a.plus (s 11) 24) fun auth =>
    let t := put s 28 auth
    if auth = 0 then execute a code k (inputBase+101) t else execute a code k (inputBase+17) t

private theorem checkPointers (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+7) (inputBase+10) r =
      let s := put (put (put r 5 (a.plus (r 13) (2^64-5))) 6 (a.plus 0 (2^64-2))) 17
        (a.plus 0 0)
      pointerGate a k s := by rfl

private theorem fail (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+1) (inputBase+100) r =
      execute a code k (inputBase+101) (put r 17 (a.plus 0 0)) := by rfl

private theorem finish (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+2) (inputBase+101) r =
      dispatch code.length (jalrTarget (r 1) 0) (put r 10 (a.plus (r 17) 0))
        (execute a code k) := by rfl

/-- Clear the optional receipt in the order used by the linked stores. -/
def clearReceipt (m : RAM) (p : Nat) : RAM :=
  if p = 0 then m else
  let m := storeLE m 4 (p+16) 0
  let m := storeLE m 4 p 0
  let m := storeLE m 4 (p+4) 0
  let m := storeLE m 4 (p+8) 0
  storeLE m 4 (p+12) 0

def resetWorkspace (m : RAM) (w : Nat) : RAM :=
  if w = 0 then m else storeLE m 4 (w+3068) 0

def initial (m : RAM) (r : Registers) : RAM :=
  resetWorkspace (clearReceipt m (r 16)) (r 10)

def invalid (r : Registers) (m : RAM) : Prop :=
  r 10 = 0 ∨ r 11 = 0 ∨ (r 13 ≠ 3 ∧ r 13 ≠ 4) ∨ r 12 = 0 ∨ readLE m 8 (r 11+24) = 0

def checkedArgs (r : Registers) (m : RAM) : Registers :=
  let s := put r 17 (add (r 10) 2047)
  let s := put (put (put s 5 (rv.plus (s 13) (2^64-5))) 6 (rv.plus 0 (2^64-2))) 17 (rv.plus 0 0)
  put s 28 (readLE m 8 (r 11+24))

def needsAuth (r : Registers) : Prop :=
  r 10 ≠ 0 ∧ r 11 ≠ 0 ∧ (r 13 = 3 ∨ r 13 = 4) ∧ r 12 ≠ 0

/-- The initial checks use only stores, an external transfer, and a
single load from the authentication slot. This lets us check the same
path with a finite memory map that can reject other reads. -/
structure Handles (drive : Trace → RAM → Trace × RAM) (r : Registers) : Prop where
  store : ∀ n a v t m, drive (.write n a v t) m = drive t (storeLE m n a v)
  auth : needsAuth r → ∀ k m,
    drive (.read 8 (r 11+24) k) m = drive (k (readLE m 8 (r 11+24))) m
  tail : ∀ dest s m, drive (.tail dest s) m = (.tail dest s, m)

/-- The predicates mention the actual memory seen by the callback load.
No assumption about the contents of that field is needed. -/
def Gate (drive : Trace → RAM → Trace × RAM) (r : Registers) (m : RAM) (k : Nat)
    (out : Trace × RAM) : Prop :=
  (invalid r m ∧ Returned r 0 out.1 ∧ out.2 = m) ∨
  (¬ invalid r m ∧ ∃ n, k ≤ n ∧ out = drive (execute rv code n (inputBase+17) (checkedArgs r m)) m)

structure Inputs (r : Registers) : Prop where
  workspace : r 10 + 3072 ≤ 2^64
  verifier : r 11 + 32 ≤ 2^64
  count : r 13 < 2^64
  receipt : r 16 + 20 ≤ 2^64

structure Bounds (r : Registers) : Prop extends Inputs r where
  ret : ReturnAddress code.length (r 1)

/-- The shared function can return outside the image or back into the
pooled wrapper. Keep the exact indirect target and spare instruction
budget until the caller resolves this dispatch. -/
def Rejected (drive : Trace → RAM → Trace × RAM) (r : Registers) (m : RAM)
    (k : Nat) (out : Trace × RAM) : Prop :=
  ∃ s n, Preserved r s ∧ s 10 = 0 ∧ k ≤ n ∧
    out = drive (dispatch code.length (jalrTarget (r 1) 0) s (execute rv code n)) m

def Shared (drive : Trace → RAM → Trace × RAM) (r : Registers) (m : RAM)
    (k : Nat) (out : Trace × RAM) : Prop :=
  (invalid r m ∧ Rejected drive r m k out) ∨
  (¬ invalid r m ∧ ∃ n, k ≤ n ∧ out = drive (execute rv code n (inputBase+17) (checkedArgs r m)) m)

variable {r : Registers}

section
variable {drive : Trace → RAM → Trace × RAM} (access : Handles drive r)
include access

omit access in
private theorem reject {s : Registers} (m : RAM) (k n : Nat)
    (enough : k ≤ n) (keep : Preserved r s)
    (zero : s 17 = 0) (bad : invalid r m) :
    Shared drive r m k (drive (execute rv code (n+2) (inputBase+101) s) m) := by
  rw [finish, zero, keep 1 rfl]
  exact Or.inl ⟨bad, _, n, keep.trans (.put_reg _ 10 (rv.plus 0 0) rfl), rfl, enough, rfl⟩

omit access in
private theorem count_test (n : Nat) (fits : n < 2^64) :
    rv.plus n (2^64-5) < rv.plus 0 (2^64-2) ↔ n ≠ 3 ∧ n ≠ 4 := by
  change (n + (2^64-5)) % 2^64 < 2^64-2 ↔ _
  omega

private theorem afterCount (m : RAM) (k : Nat) (h : Inputs r)
    (workspace : r 10 ≠ 0) (verifier : r 11 ≠ 0)
    (u : Registers) (keep : Preserved r u) (zero : u 17 = 0)
    (host : u 11 = r 11) (itemsPtr : u 12 = r 12)
    (count : u 5 < u 6 ↔ r 13 ≠ 3 ∧ r 13 ≠ 4)
    (loaded : put u 28 (readLE m 8 (r 11+24)) = checkedArgs r m) :
    Shared drive r m k (drive (pointerGate rv (k+2) u) m) := by
  rw [pointerGate, host, itemsPtr]
  have addr : rv.plus (r 11) 24 = r 11 + 24 :=
    Nat.mod_eq_of_lt (by have := h.verifier; omega)
  split
  · rename_i bad
    exact reject m k (k+3) (by omega) keep zero (.inr (.inr (.inl (count.mp bad))))
  rename_i bad
  split
  · rename_i items
    exact reject m k (k+2) (by omega) keep zero (.inr (.inr (.inr (.inl items))))
  rename_i items
  have want : needsAuth r := by
    have : ¬ (r 13 ≠ 3 ∧ r 13 ≠ 4) := mt count.mpr bad
    exact ⟨workspace, verifier, by omega, items⟩
  rw [addr, access.auth want]
  by_cases auth : readLE m 8 (r 11+24) = 0
  · rw [if_pos auth]
    exact reject m k k (by omega) (keep.trans (.put_reg _ 28 (readLE m 8 (r 11+24)) rfl)) zero
      (.inr (.inr (.inr (.inr auth))))
  rw [if_neg auth, loaded]
  have ok : ¬ invalid r m := by
    rintro (w | v | n | i | a)
    · exact workspace w
    · exact verifier v
    · exact bad (count.mpr n)
    · exact items i
    · exact auth a
  exact Or.inr ⟨ok, k+2, by omega, rfl⟩

private theorem pointers (m : RAM) (k : Nat) (h : Inputs r)
    (workspace : r 10 ≠ 0) (verifier : r 11 ≠ 0) :
    Shared drive r m k (drive (execute rv code (k+2+7) (inputBase+10) (put r 17 (add (r 10) 2047))) m) := by
  let s := put r 17 (add (r 10) 2047)
  let u := put (put (put s 5 (rv.plus (s 13) (2^64-5))) 6 (rv.plus 0 (2^64-2))) 17 (rv.plus 0 0)
  have keep : Preserved r u :=
    (((Preserved.put_reg r 17 _ rfl).trans (.put_reg _ 5 _ rfl)).trans
      (.put_reg _ 6 _ rfl)).trans (.put_reg _ 17 _ rfl)
  -- Keep the operands abstract while reducing the two register reads.
  -- Unfolding addition by a sign-extended negative immediate is expensive.
  have compare (x y : Nat) (hxy : x < y ↔ r 13 ≠ 3 ∧ r 13 ≠ 4) :
      let t := put (put (put s 5 x) 6 y) 17 (rv.plus 0 0)
      t 5 < t 6 ↔ r 13 ≠ 3 ∧ r 13 ≠ 4 := hxy
  have count : u 5 < u 6 ↔ r 13 ≠ 3 ∧ r 13 ≠ 4 :=
    compare _ _ (count_test (s 13) h.count)
  have eq : execute rv code (k+2+7) (inputBase+10) s = pointerGate rv (k+2) u :=
    checkPointers rv s (k+2)
  exact (congrArg (fun t : Trace => Shared drive r m k (drive t m)) eq).mpr
    (afterCount access m k h workspace verifier u keep rfl rfl rfl count rfl)

private theorem workspace (m : RAM) (k : Nat) (h : Inputs r) :
    Shared drive r (resetWorkspace m (r 10)) k (drive (execute rv code (k+2+7+4) (inputBase+6) r) m) := by
  rw [resetError, resetWorkspace]
  by_cases w : r 10 = 0
  · rw [if_pos w, if_pos w, fail]
    exact reject m k (k+9) (by omega) (.put_reg _ 17 (rv.plus 0 0) rfl) rfl (Or.inl w)
  rw [if_neg w, if_neg w, access.store]
  have addr : rv.plus (rv.plus (r 10) 2047) 1021 = r 10+3068 := by
    change ((r 10 + 2047) % 2^64 + 1021) % 2^64 = _
    have := h.workspace
    omega
  rw [show (put r 17 (rv.plus (r 10) 2047)) 17 = rv.plus (r 10) 2047 by rfl, addr]
  split
  · rename_i noHost
    rw [fail]
    exact reject (storeLE m 4 (r 10+3068) 0) k (k+6) (by omega)
      ((Preserved.put_reg _ 17 (rv.plus (r 10) 2047) rfl).trans
      (.put_reg _ 17 (rv.plus 0 0) rfl)) rfl (Or.inr (Or.inl noHost))
  · exact pointers access (storeLE m 4 (r 10+3068) 0) k h w (by assumption)

/-- Every initial pointer and item-count check up to the first witness
load. Invalid arguments return to the caller with the initialized RAM.
Otherwise execution continues at the first item with the callback in t3. -/
theorem verifyInput (m : RAM) (k : Nat) (h : Inputs r) :
    Shared drive r (initial m r) k (drive (execute rv code (k+19) inputBase r) m) := by
  rw [clear, initial, clearReceipt]
  by_cases out : r 16 = 0
  · rw [if_pos out, if_pos out]
    obtain failed | passed := workspace access m (k+5) h
    · obtain ⟨bad, s, n, keep, zero, enough, rest⟩ := failed
      exact Or.inl ⟨bad, s, n, keep, zero, by omega, rest⟩
    · obtain ⟨valid, n, enough, rest⟩ := passed
      exact Or.inr ⟨valid, n, by omega, rest⟩
  rw [if_neg out, if_neg out]
  have ptr (i : Nat) (small : i ≤ 16) : rv.plus (r 16) i = r 16 + i :=
    Nat.mod_eq_of_lt (by have := h.receipt; omega)
  rw [ptr 16 (by decide), ptr 0 (by decide), ptr 4 (by decide),
      ptr 8 (by decide), ptr 12 (by decide)]
  rw [access.store, access.store, access.store, access.store, access.store]
  exact workspace access _ k h

end

theorem entry_with {drive : Trace → RAM → Trace × RAM}
    (access : Handles drive (standaloneArgs r))
    (m : RAM) (k : Nat) (h : Bounds (standaloneArgs r)) :
    Gate drive (standaloneArgs r) (initial m (standaloneArgs r)) k
      (drive (linked text (k+24) r) m) := by
  have room : r 14 + 20 ≤ 2^64 := h.receipt
  rw [standalone (k+19) (by omega : r 14 < 2^64)]
  obtain fail | live := verifyInput access m k h.toInputs
  · obtain ⟨bad, s, n, keep, zero, _, result⟩ := fail
    have ret := h.ret
    rw [target_aligned ret.fits ret.aligned, dispatch,
        if_neg (fun h => h ret.aligned), if_neg ret.outside, access.tail] at result
    rw [result]
    exact Or.inl ⟨bad, ⟨rfl, zero, keep⟩, rfl⟩
  · exact Or.inr live

theorem drive_entry (m : RAM) (k : Nat) (h : Bounds (standaloneArgs r)) :
    Gate Trace.drive (standaloneArgs r) (initial m (standaloneArgs r)) k
      ((linked text (k+24) r).drive m) :=
  entry_with (drive := Trace.drive)
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ m k h

end RegScript.RV64.Verifier
