import RegScript.Nano.Storage.StoreFrame

namespace RegScript.NanoBase.OperandFrame.StoreFrame

private def pos (id : Fin bs) (cells n : Nat) := 16+id.val*(1+cells)+n

private theorem ordered (a b : Fin bs) (cells i j : Nat) (lt : a.val<b.val) (hi : i≤cells) :
    pos a cells i<pos b cells j := by
  have gap := Nat.mul_le_mul_right (1+cells) (show a.val+1≤b.val from lt)
  rw [Nat.add_mul,Nat.one_mul] at gap; unfold pos; omega

private theorem separated (a b : Nat) (distinct : a≠b) (left : offset+n≤Width) (right : off+k≤Width)
    (fit : a*Width+offset+n≤m) (room : b*Width+off+k≤m) :
    before (Layout.slice (a*Width+offset) fit) (Layout.slice (b*Width+off) room) := by
  have divide : (a+1)*Width≤b*Width ∨ (b+1)*Width≤a*Width := by
    by_cases ab : a<b
    · exact .inl (Nat.mul_le_mul_right Width ab)
    · exact .inr (Nat.mul_le_mul_right Width (show b+1≤a by omega))
  simp only [Nat.add_mul,Nat.one_mul] at divide
  intro i; have := i.isLt; simp [Layout.slice]; omega

/-- Different banks have disjoint age rows even when both use equal
slot indices. The row stride includes the header of every bank. -/
theorem banks_slots (a b : Fin bs) (i j : Fin cs) (diff : a≠b) :
    before ((bank a cs).slots i) ((bank b cs).slots j) := by
  have within (id : Fin bs) (ix : Fin cs) : pos id cs (ix.val+1)*Width+0+Width≤size bs cs := by
    have gap := Nat.mul_le_mul_right (1+cs) id.isLt
    change (id.val+1)*(1+cs)≤bs*(1+cs) at gap
    rw [Nat.add_mul,Nat.one_mul] at gap
    have row : pos id cs (ix.val+1)+1≤rows bs cs := by unfold pos rows baseRows; have := ix.isLt; omega
    have total := Nat.mul_le_mul_right Width row
    simpa [size,Nat.add_mul] using total
  apply separated (pos a cs (i.val+1)) (pos b cs (j.val+1)) _ (by decide) (by decide) (within a i) (within b j)
  have ne : a.val≠b.val := fun h => diff (Fin.ext h)
  by_cases lt : a.val<b.val
  · exact Nat.ne_of_lt (ordered a b cs _ _ lt i.isLt)
  · exact Nat.ne_of_gt (ordered b a cs _ _ (by omega) j.isLt)

theorem count_config (id : Fin bs) (cs : Nat) (i : Fin 64) :
    (bank id cs).count.pin i=(bankConfig id cs).pin ⟨12+i.val,by have := i.isLt; omega⟩ := by
  apply Fin.ext; change _*Width+12+i.val=_*Width+0+(12+i.val); omega

theorem config_count_off (b id : Fin bs) (cs : Nat) (ne : b≠id) : before (bankConfig b cs) (bank id cs).count := by
  intro i
  cases h : (bank id cs).count.localPin ((bankConfig b cs).pin i) with
  | none => rfl
  | some j =>
    have eq := (bank id cs).count.pin_read _ j h
    have bad := configs_before b id cs ne i
    rw [←eq,count_config,(bankConfig id cs).read_pin] at bad; contradiction

theorem slot_count_off (b id : Fin bs) (i : Fin cs) : before ((bank b cs).slots i) (bank id cs).count := by
  intro j
  cases h : (bank id cs).count.localPin (((bank b cs).slots i).pin j) with
  | none => rfl
  | some k =>
    have eq := (bank id cs).count.pin_read _ k h
    have bad := config_slot b id i j
    change (bankConfig id cs).localPin (((bank b cs).slots i).pin j)=none at bad
    rw [←eq,count_config,(bankConfig id cs).read_pin] at bad; contradiction

end RegScript.NanoBase.OperandFrame.StoreFrame
