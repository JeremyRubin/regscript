import RegScript.CSource.Physical.ActiveBank
import RegScript.CSource.Physical.Lowering

namespace RegScript.CSource.Physical.ActiveBank
open VM DeclaredBanks BankStorage Extensions
open ReleaseMachine (Op)

variable {ctx : Invocation}

private def cuts (d : Descriptor) (front back : UInt64) : Option (Nat × Nat) :=
  (BankSource.trimWords d.first.toUInt32 d.count.toUInt32 d.shape.capacity.toUInt32 front back).map
    (fun p => (p.1.toNat,p.2.toNat))

private theorem cuts_eq (s : Machine ctx) {id : Nat} {d : Descriptor}
    (found : s.table.banks[id]? = some d) (front back : UInt64) :
    cuts d front back =
      if front.toNat ≤ d.count ∧ back.toNat ≤ d.count - front.toNat then
        let left := d.count - front.toNat - back.toNat
        some (BankSource.keptStart d.first d.shape.capacity front.toNat left,left)
      else none := by
  have mem := List.mem_iff_getElem?.mpr ⟨id,found⟩
  have valid := (s.valid.1 d mem).1
  have limit := s.valid.2.2 d mem
  have start : d.first < d.shape.capacity := valid.1
  have count : d.count ≤ d.shape.capacity := valid.2.1
  have a : d.first.toUInt32.toNat = d.first := Nat.mod_eq_of_lt (by omega)
  have b : d.count.toUInt32.toNat = d.count := Nat.mod_eq_of_lt (by omega)
  have c : d.shape.capacity.toUInt32.toNat = d.shape.capacity := Nat.mod_eq_of_lt (by omega)
  rw [cuts,BankSource.trim_exact _ _ _ _ _ (by omega) (by omega) (by omega),a,b,c]

private def cut (s : Machine ctx) (id : Nat) (front back : UInt64) :
    Option (Unit × Machine ctx) :=
  match found : s.table.banks[id]? with
  | none => none
  | some d =>
    match result : cuts d front back with
    | none => none
    | some (pos,left) =>
      have ok := (cuts_eq s found front back).symm.trans result
      have fits : front.toNat ≤ d.count := by split at ok <;> simp_all
      let change := keep s found front.toNat back.toNat fits
      have head : (pos,left) =
          (BankSource.keptStart d.first d.shape.capacity front.toNat (d.count-front.toNat-back.toNat),
           d.count-front.toNat-back.toNat) := by
        split at ok
        · exact (Option.some.inj ok).symm
        · contradiction
      have same : (⟨s.table.arena,pos,left⟩ : Resident) = change.resident := by
        have head := Prod.mk.inj head
        rw [head.1,head.2]
        rfl
      let r : Replacement d s.table.arena
          (((d.view s.table.arena).values.drop front.toNat).take (d.count-front.toNat-back.toNat)) :=
        ⟨⟨s.table.arena,pos,left⟩,by rw [same]; exact change.framed,
          by rw [same]; exact change.bounds,by rw [same]; exact change.sane,
          by rw [same]; exact change.contents⟩
      some ((),publish s found r)

private def trimValues (id : Nat) (front back : UInt64) : Op Unit := do
  let b ← ReleaseMachine.bank id
  let xs ← liftM (Trim.trimmed b.values front.toNat back.toNat)
  ReleaseMachine.setBank id {b with values := xs}

private def trimAction (id : Nat) (front back : UInt64) : Action ctx (trimValues id front back) where
  run s := cut s id front back
  correct s := by
    dsimp only [cut]
    split
    · rename_i miss
      simp [trimValues,ReleaseMachine.bank,bind,StateT.bind,bank_view,miss]
    · rename_i d found
      have size : (d.view s.table.arena).values.length = d.count := by
        simp [Descriptor.view,Descriptor.ring,Descriptor.resident,Resident.view]
      split
      · rename_i result
        rw [cuts_eq s found] at result
        split at result
        · contradiction
        · rename_i bad
          simp [trimValues,ReleaseMachine.bank,bind,StateT.bind,bank_view,found,
            Trim.trimmed,guard,size,bad,failure]
          rfl
      · rename_i pos left result
        rw [cuts_eq s found] at result
        split at result
        · rename_i bounds
          simp [trimValues,ReleaseMachine.bank,bind,StateT.bind,bank_view,found,
            Trim.trimmed,guard,size,bounds,publish_view]
          rfl
        · contradiction

private def Stable (f : Op α) := ∀ s v t, f s = some (v,t) → t.banks = s.banks

private theorem stableBind {f : Op α} {g : α → Op β}
    (left : Stable f) (right : ∀ x, Stable (g x)) : Stable (f >>= g) := by
  intro s y t got
  obtain ⟨⟨x,u⟩,hit,done⟩ := Option.bind_eq_some_iff.mp got
  exact (right x u y t done).trans (left s x u hit)

private theorem stablePure (v : α) : Stable (pure v) := by
  intro s x t hit; cases hit; rfl

private theorem stableLift (v : Option α) : Stable (liftM v) := by
  intro s x t hit; cases v <;> cases hit; rfl

private theorem stableGuard (p : Prop) [Decidable p] : Stable (guard p : Op Unit) := by
  unfold guard; split
  · exact stablePure _
  · intro _ _ _ hit; cases hit

private theorem stableBank (id : Nat) : Stable (ReleaseMachine.bank id) := by
  intro s x t hit
  unfold ReleaseMachine.bank at hit
  cases found : s.banks[id]? <;> rw [found] at hit <;> cases hit
  rfl

private theorem stableGet : Stable (get : Op ReleaseMachine.State) := by
  intro s x t hit; cases hit; rfl

private theorem stableByte : Stable ReleaseMachine.codeByte := by
  intro s x t hit
  unfold ReleaseMachine.codeByte at hit
  split at hit <;> cases hit <;> rfl

private theorem stableNumber (ord : Option Nat) :
    Stable (ReleaseWords.readNumber (ReleaseMachine.effects ord)) := by
  unfold ReleaseWords.readNumber ReleaseMachine.effects
  apply stableBind stableByte; intro sel
  apply stableBind _ (fun _ => stableLift _)
  simp only [ReleaseMachine.source,ReleaseMachine.peek]
  split
  · exact stableBind stableGet fun _ => stablePure _
  split
  · exact stablePure _
  split
  · exact stablePure _
  split
  · exact stableBind (stableLift _) fun _ => stablePure _
  apply stableBind (stableGuard _); intro _
  split
  · exact stableBind (stableBank _) fun _ => stableLift _
  apply stableBind (stableLift _); intro _
  apply stableBind (stableBank _); intro _
  apply stableBind (stableGuard _); intro _
  exact stableBind (stableBank _) fun _ => stableLift _

/-- The two words may both name the target. Reads can consume code but do
not change the selected descriptor before the final metadata update. -/
private theorem trimWordsEq (ord : Option Nat) (id : Nat) :
    (do
      let b ← ReleaseMachine.bank id
      let front ← ReleaseWords.readNumber (ReleaseMachine.effects ord)
      let back ← ReleaseWords.readNumber (ReleaseMachine.effects ord)
      let values ← liftM (Trim.trimmed b.values front.toNat back.toNat)
      ReleaseMachine.setBank id {b with values}) = (do
      let _ ← ReleaseMachine.bankCount id
      let front ← ReleaseWords.readNumber (ReleaseMachine.effects ord)
      let back ← ReleaseWords.readNumber (ReleaseMachine.effects ord)
      trimValues id front back) := by
  funext s
  simp only [ReleaseMachine.bankCount,bind_assoc,pure_bind]
  simp only [bind,StateT.bind]
  cases read : ReleaseMachine.bank id s with
  | none => rfl
  | some pair =>
    obtain ⟨b,t⟩ := pair
    have found : t.banks[id]? = some b := by
      unfold ReleaseMachine.bank at read
      cases hit : s.banks[id]? <;> rw [hit] at read <;> cases read
      exact hit
    dsimp only [Option.bind_some]
    cases a : ReleaseWords.readNumber (ReleaseMachine.effects ord) t with
    | none => rfl
    | some pair =>
      obtain ⟨front,u⟩ := pair
      dsimp only [Option.bind_some]
      cases c : ReleaseWords.readNumber (ReleaseMachine.effects ord) u with
      | none => rfl
      | some pair =>
        obtain ⟨back,v⟩ := pair
        have selected : ReleaseMachine.bank id v = some (b,v) := by
          rw [ReleaseMachine.bank,stableNumber _ _ _ _ c,stableNumber _ _ _ _ a,found]
          rfl
        simp only [trimValues,bind,StateT.bind,Option.bind_some,selected]

private def clearAction (id : Nat) : Action ctx (do
    let b ← ReleaseMachine.bank id
    ReleaseMachine.setBank id {b with values := []}) where
  run s := match found : s.table.banks[id]? with
    | none => none
    | some d => some ((),publish s found (keep s found d.count 0 (Nat.le_refl _)))
  correct s := by
    dsimp only
    split
    · rename_i miss
      simp [bind,StateT.bind,ReleaseMachine.bank,bank_view,miss]
    · rename_i d found
      simp [bind,StateT.bind,ReleaseMachine.bank,bank_view,found,publish_view]
      rfl

def trim (ord : Option Nat) : Action ctx (Trim.trim ord) := by
  unfold Trim.trim
  apply bindAction codeByte; intro region
  apply bindAction (guardAction _); intro _
  dsimp only
  by_cases all : region &&& 0x80 != 0
  · simp only [all,↓reduceIte,pure_bind]
    exact clearAction _
  · simp only [all,Bool.false_eq_true,↓reduceIte,trimWordsEq]
    apply bindAction (count _); intro _
    apply bindAction (number ord); intro front
    apply bindAction (number ord); intro back
    exact trimAction _ front back

end RegScript.CSource.Physical.ActiveBank
