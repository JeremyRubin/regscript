import RegScript.CSource.Physical.Store

namespace RegScript.CSource.ResidentRegisters
open VM DeclaredBanks BankStorage

def File.push (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id : Nat) (ow : Bool) (v : Bytes) : Option (Unit × Table) :=
  t.update id fun d r => do
    guard (Bool.not (pushDenied r d.shape ow v))
    let a := f.store b bankBytes r.arena d (ring.push.eval r.count 0) v
    if r.count < d.shape.capacity then return ((),⟨a,r.first,r.count+1⟩)
    else return ((),⟨a,ring.advance Deque.index r.first d.shape.capacity,r.count⟩)

def File.replace (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id age : Nat) (v : Bytes) : Option (Unit × Table) :=
  t.update id fun d r =>
    if age < r.count ∧ d.shape.accepts v then
      let a := f.store b bankBytes r.arena d (ring.peek.eval r.count age) v
      some ((),{r with arena := a})
    else none

variable {bankBytes : Nat} {t : Table}

theorem File.push_eq (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (id : Nat) (ow : Bool) (v : Bytes) :
    f.push b bankBytes t id ow v = t.push id ow v := by
  unfold File.push Table.push Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
    have live : ring.push.eval d.count 0 ≤ d.shape.capacity := by
      rw [ring_eq]
      exact (valid.1 d member).1.2.1
    simp only [bind,Option.bind_some,insertValue,DeclaredBanks.push,Descriptor.resident]
    by_cases ok : Bool.not (pushDenied (d.resident t.arena) d.shape ow v) = true
    · have size : v.length ≤ d.shape.width := by
        apply Nat.le_of_not_gt
        intro large
        simp [pushDenied,RestrictedC.SlotCodec.reject,large] at ok
      unfold Descriptor.resident at ok
      rw [f.store_eq b valid fits bound member live size]
      by_cases room : d.count < d.shape.capacity <;> simp [room,ok,guard]
    · unfold Descriptor.resident at ok
      simp [guard,ok,failure]

theorem File.replace_eq (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (id age : Nat) (v : Bytes) :
    f.replace b bankBytes t id age v = t.replace id age v := by
  unfold File.replace Table.replace Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
    simp only [bind,Option.bind_some,putAge,Descriptor.resident]
    by_cases ok : age < d.count ∧ d.shape.accepts v
    · have live : ring.peek.eval d.count age ≤ d.shape.capacity := by
        simp only [ring_eq,RestrictedC.ringProgram,RestrictedC.RingPosition.eval]
        exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) (valid.1 d member).1.2.1)
      have size := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.2).1
      rw [f.store_eq b valid fits bound member live size]
      simp [ok,ring_eq,RestrictedC.ringProgram,RestrictedC.RingPosition.eval]
    · simp [ok]

end RegScript.CSource.ResidentRegisters
