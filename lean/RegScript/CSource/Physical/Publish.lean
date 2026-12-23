import RegScript.CSource.Physical.Input

namespace RegScript.CSource.ResidentRegisters
open VM DeclaredBanks BankStorage

def File.push (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id : Nat) (ow : Bool) (x : ValueInput) : Option (Unit × Table) :=
  t.update id fun d r => do
    guard (!(RestrictedC.SlotCodec.reject d.shape.stride d.shape.width x.length ||
      (!ow && r.count == d.shape.capacity)))
    let a := f.storeInput b bankBytes r.arena d (ring.push.eval r.count 0) x
    if r.count < d.shape.capacity then return ((),⟨a,r.first,r.count+1⟩)
    else return ((),⟨a,ring.advance Deque.index r.first d.shape.capacity,r.count⟩)

def File.replace (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id age : Nat) (x : ValueInput) : Option (Unit × Table) :=
  t.update id fun d r =>
    if age < r.count ∧ !RestrictedC.SlotCodec.reject d.shape.stride d.shape.width x.length then
      let a := f.storeInput b bankBytes r.arena d (ring.peek.eval r.count age) x
      some ((),{r with arena := a})
    else none

variable {bankBytes : Nat} {t : Table}

theorem File.push_eq (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (id : Nat) (ow : Bool) {x : ValueInput} {v : Bytes}
    (names : x.names f b t v) :
    f.push b bankBytes t id ow x = t.push id ow v := by
  unfold File.push Table.push Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
    have live : ring.push.eval d.count 0 ≤ d.shape.capacity := by
      rw [ring_eq]
      exact (valid.1 d member).1.2.1
    simp only [bind,Option.bind_some,insertValue,DeclaredBanks.push,Descriptor.resident]
    rw [ValueInput.names_length names]
    by_cases ok : Bool.not (pushDenied (d.resident t.arena) d.shape ow v) = true
    · have size : v.length ≤ d.shape.width := by
        apply Nat.le_of_not_gt
        intro large
        simp [pushDenied,RestrictedC.SlotCodec.reject,large] at ok
      simp only [pushDenied,Descriptor.resident] at ok
      rw [f.storeInput_eq b valid fits bound member live names size,
          f.store_eq b valid fits bound member live size]
      by_cases room : d.count < d.shape.capacity <;> simp [pushDenied,room,ok,guard]
    · simp only [pushDenied,Descriptor.resident] at ok
      simp [pushDenied,guard,ok,failure]

private theorem input_accepts (d : Descriptor) {f : File} {b : BatchCursor.Storage}
    {x : ValueInput} {v : Bytes} (names : x.names f b t v) :
    (!RestrictedC.SlotCodec.reject d.shape.stride d.shape.width x.length) = d.shape.accepts v := by
  cases var : d.shape.isVariable <;> by_cases fits : v.length ≤ d.shape.width <;>
    simp [ValueInput.names_length names,RestrictedC.SlotCodec.reject,Shape.stride,
      Shape.accepts,bne_eq,var,fits,Nat.not_lt_of_ge,Nat.lt_of_not_ge]

/-- The last forward slot is the predecessor of the old first slot.
Address it before publishing the new descriptor. -/
def File.pushFront (f : File) (b : BatchCursor.Storage) (bankBytes : Nat) (t : Table)
    (id : Nat) (x : ValueInput) : Option (Unit × Table) :=
  t.update id fun d r =>
    if r.count < d.shape.capacity ∧ !RestrictedC.SlotCodec.reject d.shape.stride d.shape.width x.length then
      let a := f.storeInput b bankBytes r.arena d (d.shape.capacity-1) x
      some ((),⟨a,previous r.first d.shape.capacity,r.count+1⟩)
    else none

theorem File.pushFront_eq (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (id : Nat) {x : ValueInput} {v : Bytes}
    (names : x.names f b t v) :
    f.pushFront b bankBytes t id x = t.pushFront id v := by
  unfold File.pushFront Table.pushFront Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
    have first : d.first < d.shape.capacity := (valid.1 d member).1.1
    have live : d.shape.capacity-1 ≤ d.shape.capacity := by omega
    have slot : Deque.index d.first (d.shape.capacity-1) d.shape.capacity =
        previous d.first d.shape.capacity := by
      unfold Deque.index previous
      split <;> split <;> omega
    simp only [bind,Option.bind_some,input_accepts d names,Descriptor.resident]
    by_cases ok : d.count < d.shape.capacity ∧ d.shape.accepts v
    · have size := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.2).1
      rw [f.storeInput_eq b valid fits bound member live names size,
        f.store_eq b valid fits bound member live size]
      simp [slot,prepend,ok]
    · simp [ok]

theorem File.replace_eq (f : File) (b : BatchCursor.Storage) (valid : t.valid)
    (fits : t.fits bankBytes) (bound : bankBytes ≤ 520000) (id age : Nat) {x : ValueInput} {v : Bytes}
    (names : x.names f b t v) :
    f.replace b bankBytes t id age x = t.replace id age v := by
  unfold File.replace Table.replace Table.update
  cases selected : t.banks[id]? with
  | none => rfl
  | some d =>
    have member := List.mem_iff_getElem?.mpr ⟨id,selected⟩
    simp only [bind,Option.bind_some,putAge,Descriptor.resident]
    simp only [input_accepts d names]
    by_cases ok : age < d.count ∧ d.shape.accepts v
    · have live : ring.peek.eval d.count age ≤ d.shape.capacity := by
        simp only [ring_eq,RestrictedC.ringProgram,RestrictedC.RingPosition.eval]
        exact Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (Nat.sub_le ..) (valid.1 d member).1.2.1)
      have size := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.2).1
      rw [f.storeInput_eq b valid fits bound member live names size,
          f.store_eq b valid fits bound member live size]
      simp [ok,ring_eq,RestrictedC.ringProgram,RestrictedC.RingPosition.eval]
    · simp [ok]

end RegScript.CSource.ResidentRegisters
