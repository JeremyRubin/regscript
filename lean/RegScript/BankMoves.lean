import RegScript.BankSlotReads
import RegScript.CSourceBankStorage

namespace RegScript.CSource.DeclaredBanks
open BankStorage RestrictedC

def Resident.at (r : Resident) (o : Nat) (s : Shape) (forward : Nat) : Bytes :=
  payload r.arena (slotCode.eval o s.stride (Deque.index r.first forward s.capacity)) s

theorem at_eq {r : Resident} {o : Nat} {s : Shape} (good : (r.view o s).sane s)
    {i : Nat} (live : i < r.count) : r.at o s i = (r.view o s).atForward s i := by
  have hv : (r.view o s).atForward s i ∈ (r.view o s).view s := by
    have within : i < ((r.view o s).view s).length := by simpa [Resident.view] using live
    simpa using List.getElem_mem (l := (r.view o s).view s) within
  have accept := good _ hv
  have len : ((r.view o s).atForward s i).length ≤ s.width := (Bool.and_eq_true_iff.mp accept).1 |> of_decide_eq_true
  unfold Resident.at
  rw [slot_code]
  exact payload_eq r.arena o (Deque.index r.first i s.capacity) s len

def peek (r : Resident) (o : Nat) (s : Shape) (age : Nat) : Option Bytes :=
  if age < r.count then some (r.at o s (ring.peek.eval r.count age)) else none

theorem peek_eq (r : Resident) (o : Nat) (s : Shape) (age : Nat) (good : (r.view o s).sane s) :
    peek r o s age = BankStorage.peek ((r.view o s).view s) age := by
  rw [← BankStorage.peek_eq]
  by_cases live : age < r.count
  · simp [peek, Ring.peek, ring_eq, ringProgram, RingPosition.eval, Resident.view, live, at_eq good (show r.count-1-age < r.count by omega)]
  · simp [peek, Ring.peek, Resident.view, live]

def pop (r : Resident) (o : Nat) (s : Shape) (front : Bool) : Option (Bytes × Resident) := do
  guard (0 < r.count)
  let value := r.at o s (ring.popAt r.count front)
  let first := if front then ring.advance Deque.index r.first s.capacity else r.first
  return (value, {r with first, count := r.count-1})

theorem pop_eq (r : Resident) (o : Nat) (s : Shape) (front : Bool) (good : (r.view o s).sane s)
    (valid : (r.view o s).valid s) :
    (pop r o s front).map (fun (v,next) => (v,(next.view o s).view s)) =
      BankStorage.pop ((r.view o s).view s) front := by
  rw [← BankStorage.pop_eq _ _ _ valid]
  by_cases live : 0 < r.count
  · have idx : (if front then 0 else r.count-1) < r.count := by split <;> omega
    simp [pop, Ring.pop, guard, live, Resident.view, at_eq good idx, ring_eq, ringProgram,
      RingPosition.eval, RingProgram.popAt, RingProgram.advance]
  · simp [pop, Ring.pop, guard, failure, live, Resident.view]

/-- A full-stride memcpy reads from the original source before writing its
destination. Physical wrap-around is accounted for separately at each end. -/
def moveSuffix (m : Arena) (o stride first cap atSlot : Nat) : Nat → Arena
  | 0 => m
  | n+1 =>
    let dest := Deque.index first atSlot cap
    let src := Deque.index first (atSlot+1) cap
    let next := replaceSlot m o stride dest (project m o stride src)
    moveSuffix next o stride first cap (atSlot+1) n

theorem moveSuffix_eq (m : Arena) (o stride first cap pos n : Nat) :
    project (moveSuffix m o stride first cap pos n) o stride =
      shiftSuffix first cap pos (project m o stride) n := by
  induction n generalizing m pos with
  | zero => rfl
  | succ n ih =>
    rw [moveSuffix, shiftSuffix, ih]
    congr 1
    funext j
    apply project_replace
    intro k ge
    simp [project, Nat.not_lt.mpr ge]

def takeAt (r : Resident) (o : Nat) (s : Shape) (age : Nat) : Option (Bytes × Resident) := do
  let v ← peek r o s age
  let moved := moveSuffix r.arena o s.stride r.first s.capacity (r.count-1-age) age
  return (v,{r with arena := moved,count := r.count-1})

theorem takeAt_eq (r : Resident) (o : Nat) (s : Shape) (age : Nat) (good : (r.view o s).sane s)
    (valid : (r.view o s).valid s) :
    (takeAt r o s age).map (fun (v,next) => (v,(next.view o s).view s)) =
      (BankStorage.peek ((r.view o s).view s) age).map
        (fun v => (v,((r.view o s).view s).eraseIdx (r.count-1-age))) := by
  refine Eq.trans ?_ (take_eq (r.view o s) s age valid)
  by_cases live : age < r.count
  · simp [takeAt, peek, Ring.take, Resident.view, live, guard, moveSuffix_eq, ring_eq, ringProgram, RingPosition.eval,
        at_eq good (show r.count-1-age < r.count by omega)]
  · simp [takeAt, peek, Ring.take, Resident.view, live, guard, failure]


end RegScript.CSource.DeclaredBanks
