import RegScript.BankStorageSource
import RegScript.BankArena

namespace RegScript.BankStorage

/-- A live variable slot may be read only with its admitted length. This
invariant constrains no byte in an unused or previously removed slot. -/
def Ring.sane (r : Ring) (s : Shape) : Prop := ∀ v ∈ r.view s, s.accepts v

theorem empty_sane (r : Ring) (s : Shape) (empty : r.count = 0) : r.sane s := by
  have h : r.view s = [] := List.length_eq_zero_iff.mp (by simpa using empty)
  simp [Ring.sane,h]

theorem sane_push {r next : Ring} {s : Shape} {ow : Bool} {v : Bytes} (good : r.sane s)
    (valid : r.valid s) (ok : r.push s ow v = some next) : next.sane s := by
  have logical := push_eq r s v ow valid
  rw [ok] at logical
  unfold push at logical
  by_cases gate : s.accepts v = true ∧ (ow = true ∨ r.count < s.capacity)
  · simp [guard, gate] at logical
    intro b hb
    rw [logical] at hb
    rcases List.mem_append.mp hb with old | last
    · split at old
      · exact good b old
      · exact good b (List.mem_of_mem_tail old)
    · simpa [List.mem_singleton.mp last] using gate.1
  · simp [guard, failure, gate] at logical

/-- The byte span returned by deque_value in the shared arena. -/
def payload (m : Arena) (base : Nat) (s : Shape) : Bytes :=
  CSource.DeclaredBanks.codec.payload m base s.stride s.width

theorem header_size (m : Arena) (base : Nat) :
    ((m base).toNat ||| ((m (base+1)).toNat <<< 8)) =
      (m base).toNat + 256*(m (base+1)).toNat := by
  have sm := (m base).toNat_lt
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (show (m base).toNat < 2^8 from sm), Nat.shiftLeft_eq]
  omega

theorem payload_eq (m : Arena) (offset i : Nat) (s : Shape)
    (fits : (readValue s (project m offset s.stride i)).length ≤ s.width) :
    payload m (slotBase offset s.stride i) s = readValue s (project m offset s.stride i) := by
  let base := slotBase offset s.stride i
  let slot := project m offset s.stride i
  have lookup (j : Nat) (inBounds : j < s.stride) : slot j = m (base+j) :=
    if_pos inBounds
  change payload m base s = readValue s slot
  cases var : s.isVariable with
  | false =>
    have fixed : s.stride = s.width := by simp [Shape.stride, var]
    rw [payload, CSource.DeclaredBanks.codec_eq, RestrictedC.SlotCodec.payload, if_pos fixed, readValue, var]
    change List.ofFn (fun j : Fin s.width => m (base+j.val)) =
      List.ofFn (fun j : Fin s.width => slot (0+j.val))
    apply congrArg (List.ofFn (n := s.width))
    funext j
    simpa using (lookup j.val (by rw [fixed]; exact j.isLt)).symm
  | true =>
    have stride : s.stride = s.width+2 := by simp [Shape.stride, var]
    have hdr : storedSize slot = (m base).toNat + 256*(m (base+1)).toNat := by
      simp [storedSize, lookup 0 (by omega), lookup 1 (by omega)]
    have size : storedSize slot ≤ s.width := by simpa [readValue, var, slot] using fits
    rw [payload, CSource.DeclaredBanks.codec_eq, RestrictedC.SlotCodec.payload, if_neg (show s.stride ≠ s.width by omega)]
    simp only [CSource.DeclaredBanks.format, Nat.add_zero]
    rw [header_size, ← hdr, readValue, var]
    change List.ofFn (fun j : Fin (storedSize slot) => m (base+2+j.val)) =
      List.ofFn (fun j : Fin (storedSize slot) => slot (2+j.val))
    apply congrArg (List.ofFn (n := storedSize slot))
    funext j
    have source := lookup (2+j.val) (by have := j.isLt; omega)
    simpa [Nat.add_assoc] using source.symm

end RegScript.BankStorage
