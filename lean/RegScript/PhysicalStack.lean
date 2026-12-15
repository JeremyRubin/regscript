import RegScript.PhysicalSegments

namespace RegScript.CSource.Physical
open VM ReleaseWords DeclaredBanks EffectSimulation

private theorem pay_le (q r : Storage) (n : Nat) (ok : q.pay n = some r) :
    r.table = q.table ∧ r.remaining ≤ q.remaining := by
  unfold Storage.pay at ok
  split at ok
  · cases ok; exact ⟨rfl,Nat.sub_le ..⟩
  · contradiction

private theorem read_le (q r : Storage) (id age : Nat) (v : Bytes) (ok : q.read id age = some (v,r)) :
    r.table = q.table ∧ r.remaining ≤ q.remaining := by
  unfold Storage.read at ok
  cases h : q.table.peek id age with
  | none => simp [h] at ok
  | some b =>
    cases p : q.pay (units b.length) with
    | none => simp [h,p] at ok
    | some x =>
      simp [h,p] at ok
      rw [←ok.2]
      exact pay_le _ _ _ p

private theorem stack_le (q r : Storage) (age : Nat) (remove : Bool) (v : Bytes)
    (valid : q.table.valid) (ok : q.stackAt age remove = some (v,r)) :
    r.table.valid ∧ r.remaining ≤ q.remaining := by
  unfold Storage.stackAt at ok
  cases read : q.read 0 age with
  | none => simp [read] at ok
  | some pair =>
    obtain ⟨w,paid⟩ := pair
    obtain ⟨same,le⟩ := read_le _ _ _ _ _ read
    cases remove with
    | false => simp [read] at ok; rw [←ok.2]; exact ⟨same ▸ valid,le⟩
    | true =>
      cases bank : paid.table.banks[0]? with
      | none => simp [read,bank] at ok
      | some d =>
        cases charged : paid.pay (age*units d.shape.stride) with
        | none => simp [read,bank,charged] at ok
        | some final =>
          obtain ⟨stays,le'⟩ := pay_le _ _ _ charged
          cases shift : final.table.takeAt 0 age with
          | none => simp [read,bank,charged,install,shift] at ok
          | some pair =>
            obtain ⟨_,t⟩ := pair
            simp [read,bank,charged,install,shift] at ok
            rw [←ok.2]
            exact ⟨table_takeAt_valid _ _ _ (by rwa [stays,same]) shift,Nat.le_trans le' le⟩

/-- The storage step has already rejected an unfunded first or second
charge. Account for the exact total delta in the C counter pair while
publishing the updated physical table. -/
private def post (m : Machine total) (out : Option (α × Storage))
    (good : ∀ v r, out = some (v,r) → r.table.valid ∧ r.remaining ≤ m.balance.work.remaining.toNat) :
    Option (α × Machine total) :=
  match out with
  | none => none
  | some (v,r) => (m.balance.pay (m.balance.work.remaining.toNat-r.remaining)).map fun b =>
    (v,{m with table := r.table, valid := (good _ _ rfl).1, balance := b})

private theorem post_eq (m : Machine total) (out : Option (α × Storage))
    (good : ∀ v r, out = some (v,r) → r.table.valid ∧ r.remaining ≤ m.balance.work.remaining.toNat) :
    (post m out good).map (fun (v,z) => (v,view z)) = observe (view m) out := by
  cases out with
  | none => rfl
  | some pair =>
    obtain ⟨v,r⟩ := pair
    have rem := (good v r rfl).2
    let n := m.balance.work.remaining.toNat-r.remaining
    have funded : n ≤ m.balance.work.remaining.toNat := Nat.sub_le .. 
    have receipt := m.balance.observed n
    rw [if_pos funded] at receipt
    have left : m.balance.work.remaining.toNat - n = r.remaining := by dsimp [n]; omega
    rw [left] at receipt
    cases cost : m.balance.pay n with
    | none => simp [cost] at receipt
    | some b =>
      simp [cost] at receipt
      simp [post,←show n = m.balance.work.remaining.toNat-r.remaining from rfl,cost,observe,
        view,Storage.view,receipt]

def stackAt (age : Nat) (remove : Bool) : Action total (ReleaseMachine.stackAt age remove) where
  run m :=
    let q : Storage := ⟨m.table,m.balance.work.remaining.toNat⟩
    post m (q.stackAt age remove) fun v r h => stack_le _ _ _ _ v m.valid h
  correct := by
    intro m
    rw [post_eq]
    exact stackAt_sim ⟨m.table,m.balance.work.remaining.toNat⟩ (view m) age remove m.valid

end RegScript.CSource.Physical
