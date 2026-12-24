import RegScript.BankStorage

namespace RegScript.BankStorage
open Deque (index)

def previous (first capacity : Nat) :=
  if first = 0 then capacity - 1 else first - 1

theorem previous_lt {first capacity : Nat} (valid : first < capacity) :
    previous first capacity < capacity := by unfold previous; split <;> omega

/-- A front insertion writes only the predecessor of the oldest live slot. -/
def Ring.prepend (r : Ring) (s : Shape) (v : Bytes) : Ring :=
  let p := previous r.first s.capacity
  ⟨p,r.count+1,Deque.write r.slots p (writeValue s (r.slots p) v)⟩

theorem prepend_view (r : Ring) (s : Shape) (v : Bytes) (valid : r.valid s)
    (room : r.count < s.capacity) (fits : s.accepts v = true) :
    (r.prepend s v).view s = v :: r.view s := by
  have first := valid.1
  have prior := previous_lt first
  apply List.ext_getElem
  · simp [Ring.prepend]
  · intro i hi _
    cases i with
    | zero =>
      have start : index (previous r.first s.capacity) 0 s.capacity =
          previous r.first s.capacity := by simp [index,prior]
      simp [Ring.atForward,Ring.prepend,start,Deque.write,read_write valid.2.2 fits]
    | succ j =>
      have live : j < r.count := by simpa [Ring.prepend] using hi
      have next : index (previous r.first s.capacity) (j+1) s.capacity =
          index r.first j s.capacity := by
        unfold previous index
        repeat' first | omega | split
      have other : index r.first j s.capacity ≠ previous r.first s.capacity := by
        unfold previous index
        repeat' first | omega | split
      simp [Ring.atForward,Ring.prepend,next,Deque.write,other]

end RegScript.BankStorage
