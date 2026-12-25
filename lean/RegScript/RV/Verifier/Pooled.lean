import RegScript.RV.Verifier.Entry
import RegScript.RVSpills

/-! The pooled entry in the full link. Its local result occupies frame
bytes 4 to 23. The three saved registers occupy bytes 24 to 47. -/
namespace RegScript.RV64.Verifier.Pooled

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem location : rs_verify_pooled = address 5 := by decide

def frame (r : Registers) := r 2 - 48
def saved := [(1,40), (8,32), (9,24)]
def pushed (r : Registers) := put (put r 2 (frame r)) 8 (r 16)
def args (r : Registers) :=
  put (put (put (pushed r) 16 (frame r+4)) 9 (r 15)) 1 (address 21)

def clears (p : Nat) : List Event :=
  if p = 0 then [] else
    [.write 4 (p+16) 0, .write 4 p 0, .write 4 (p+4) 0, .write 4 (p+8) 0, .write 4 (p+12) 0]

def stores (r : Registers) :=
  Spill.saves r (frame r) saved ++ clears (r 16)

def start (m : RAM) (r : Registers) :=
  clearReceipt (applyStores (Spill.saves r (frame r) saved) m) (r 16)

structure Bounds (r : Registers) : Prop where
  room : 48 ≤ r 2
  stack : r 2 < 2^64
  output : r 16 + 20 ≤ 2^64
  balance : r 15 < 2^64

private theorem push (a : Alu) (r : Registers) (k : Nat) :
    execute a code (k+11) 5 r =
      let f := a.plus (r 2) (2^64 - 48)
      let s := put (put r 2 f) 8 (a.plus (r 16) 0)
      Spill.save a r f (if r 16 = 0 then execute a code (k+5) 16 s else
        .write 4 (a.plus (s 8) 16) (a.low 0) <|
        .write 4 (a.plus (s 8) 0) (a.low 0) <|
        .write 4 (a.plus (s 8) 4) (a.low 0) <|
        .write 4 (a.plus (s 8) 8) (a.low 0) <|
        .write 4 (a.plus (s 8) 12) (a.low 0) (execute a code k 16 s)) saved := by rfl

private theorem callInput (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+5) 16 s =
      if s 15 = 0 then execute a code (k+4) 39 s else
      let t := put (put (put s 16 (a.plus (s 2) 4)) 9 (a.plus (s 15) 0)) 1
        (auipc (address 19) 0)
      dispatch code.length (jalrTarget (t 1) 640) (put t 1 (address 21))
        (execute a code k) := by rfl

variable {r : Registers}

theorem stores_ram (m : RAM) (r : Registers) :
    consistent (stores r) m ∧ applyStores (stores r) m = start m r := by
  unfold stores start
  rw [consistent_append, stores_append]
  unfold clears clearReceipt
  split <;> exact ⟨⟨by trivial, by trivial⟩, rfl⟩

theorem setup (h : Bounds r) (k : Nat) :
    (execute rv code (k+11) 5 r).prefix (stores r)
      (fun t => ∃ n, k ≤ n ∧ t = execute rv code n 16 (pushed r)) := by
  have stack : rv.plus (r 2) (2^64-48) = frame r := by
    change (r 2 + (2^64-48)) % 2^64 = r 2 - 48
    have := h.room
    have := h.stack
    omega
  have output (i : Nat) (small : i ≤ 16) : rv.plus (r 16) i = r 16 + i :=
    Nat.mod_eq_of_lt (by have := h.output; omega)
  have slot (i : Nat) (small : i ≤ 40) : rv.plus (frame r) i = frame r + i :=
    Nat.mod_eq_of_lt (by unfold frame; have := h.stack; omega)
  rw [push, stack, output 0 (by decide)]
  dsimp only [Nat.add_zero]
  refine ⟨rfl, slot 40 (by decide), rfl, rfl, slot 32 (by decide), rfl,
    rfl, slot 24 (by decide), rfl, ?_⟩
  by_cases zero : r 16 = 0
  · rw [if_pos zero, clears, if_pos zero]
    change (execute rv code (k+5) 16 (pushed r)).prefix [] _
    rw [Trace.prefix]
    exact ⟨k+5, by omega, rfl⟩
  rw [if_neg zero, clears, if_neg zero]
  refine ⟨rfl, output 16 (by decide), rfl, rfl, output 0 (by decide), rfl,
    rfl, output 4 (by decide), rfl, rfl, output 8 (by decide), rfl,
    rfl, output 12 (by decide), rfl, ?_⟩
  rw [Trace.prefix]
  exact ⟨k, Nat.le_refl k, rfl⟩

theorem skip (balance : r 15 = 0) (k : Nat) :
    execute rv code (k+5) 16 (pushed r) = execute rv code (k+4) 39 (pushed r) := by
  rw [callInput, if_pos (show pushed r 15 = 0 from balance)]

theorem enter (h : Bounds r) (balance : r 15 ≠ 0) (k : Nat) :
    execute rv code (k+5) 16 (pushed r) = execute rv code k inputBase (args r) := by
  have sp : rv.plus (pushed r 2) 4 = frame r+4 :=
    Nat.mod_eq_of_lt (by change frame r + 4 < _; unfold frame; have := h.stack; omega)
  have copy : rv.plus (pushed r 15) 0 = r 15 := Nat.mod_eq_of_lt h.balance
  rw [callInput, if_neg (show pushed r 15 ≠ 0 from balance), sp, copy, code_length]
  dsimp only
  have target : jalrTarget (auipc (address 19) 0) 640 = address inputBase := by decide +kernel
  rw [show (put (put (put (pushed r) 16 (frame r+4)) 9 (r 15)) 1
      (auipc (address 19) 0)) 1 = auipc (address 19) 0 by rfl,
    target, dispatch, if_neg (by decide), if_pos (by decide)]
  have overwrite (s : Registers) (x y : Nat) : put (put s 1 x) 1 y = put s 1 y := by
    funext j
    by_cases e : j = 1 <;> simp [put, e]
  rw [overwrite]
  rfl

theorem drive_enter (h : Bounds r) (balance : r 15 ≠ 0) (m : RAM) (k : Nat) :
    ∃ n, k ≤ n ∧ (execute rv code (k+16) 5 r).drive m =
      (execute rv code n inputBase (args r)).drive (start m r) := by
  obtain ⟨ok, storesEq⟩ := stores_ram m r
  obtain ⟨_, ⟨n, bound, rfl⟩, rest⟩ := Trace.drive_prefix (setup h (k+5)) ok
  rw [show n = n-5+5 by omega, enter h balance, storesEq] at rest
  exact ⟨n-5, by omega, rest⟩

end RegScript.RV64.Verifier.Pooled
