import RegScript.CSourceOperandSchnorr
import RegScript.CSourceCurveLoad
import RegScript.CSourcePolicyExecEffects
import RegScript.CSourceBaseValue

namespace RegScript.CSource.CurveExec
open VM MixedExec

private theorem reference_verifies (ctx : Context) (d : Domain) : Curves.Verifies (Curves.reference ctx) ctx d := by
  intro pk sig msg _ _ _
  cases d with
  | named id =>
    have two : id = 0 ∨ id = 1 := by
      have := id.isLt
      by_cases z : id.val = 0
      · exact .inl (Fin.ext z)
      · exact .inr (Fin.ext (by change id.val = 1; omega))
    rcases two with rfl | rfl <;> rfl
  | explicit => rfl

def schnorr (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) : Option (State σ) :=
  (ResidentSchnorr.call e.fetch e.p (Curves.reference e.ctx) e.layout s.cells (Curves.curveArg s.domain)
    ord s.work dst e.program s.code).map fun (code, work, cells) => {s with code, work, cells}

theorem schnorr_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (f : ExecFrame) (pc dst : Nat)
    (a b c : UInt8) (tail : Bytes) {max budget : Nat} (good : Valid e s max budget)
    (small : budget < 2^32) (input : s.code.unread e.program = a :: b :: c :: tail)
    (ordinal : f.ordinals.head? = ord.map UInt8.toNat) :
    Option.Rel (PolicyExec.Post e tail max budget) (schnorr e s ord dst)
      (policy e.ctx f pc dst [0x24,a,b,c] (view e s)) := by
  obtain ⟨live, ws, ⟨free, owns⟩, res, budgetEq, cache⟩ := good
  let vm := {s.base with stream := s.stream.unread e.witness, site := s.cache.site.toNat}
  let raw := ResidentSchnorr.call e.fetch e.p (Curves.reference e.ctx) e.layout s.cells
    (Curves.curveArg s.domain) ord s.work dst e.program s.code
  have eq := ResidentSchnorr.policy_eq e.fetch e.p (Curves.reference e.ctx) e.ctx e.d e.sized e.layout
    s.cells free owns res s.work (by omega) vm (reference_verifies e.ctx vm.curve) f ord ordinal pc dst e.program s.code
    live a b c tail input
  change raw.map _ = (policy e.ctx f pc dst [0x24,a,b,c] (view e s)).map _ at eq
  change Option.Rel _ (raw.map _) _
  cases ran : raw with
  | none =>
    rw [ran] at eq
    cases spec : policy e.ctx f pc dst [0x24,a,b,c] (view e s) <;> rw [spec] at eq
    · exact .none
    · contradiction
  | some pair =>
    obtain ⟨r,w,cells⟩ := pair
    obtain ⟨live', owned, res', work⟩ := ResidentSchnorr.preserves owns res live e.sized (by omega) ran
    rw [ran] at eq
    cases spec : policy e.ctx f pc dst [0x24,a,b,c] (view e s) <;> rw [spec] at eq
    · contradiction
    · obtain ⟨suffix, same⟩ := Prod.mk.inj (Option.some.inj eq)
      exact .some ⟨suffix, ⟨live', ws, ⟨_, owned⟩, res', work.trans budgetEq, cache⟩, same⟩

def load (e : Env σ) (s : State σ) : Option (State σ) :=
  (CurveLoad.raw (Curves.reference e.ctx) e.program s.code s.work).map
    fun (code, work, arg) => {s with code, work, domain := CurveLoad.installed arg}

private theorem named_eq (e : Env σ) (s : State σ) (f : ExecFrame) (pc : Nat)
    (id : UInt8) (named : id = 0 ∨ id = 1) (tail : Bytes) {max budget : Nat}
    (good : Valid e s max budget) (input : s.code.unread e.program = 0 :: id :: tail) :
    Option.Rel (PolicyExec.Post e tail max budget) (load e s)
      (policy e.ctx f pc 0 [0x23,0,id] (view e s)) := by
  obtain ⟨read, live, suffix⟩ := BaseValue.advance good.1 input
  obtain ⟨_, live', suffix'⟩ := BaseValue.advance live suffix
  have compact := PolicyRead.compact_step live
  rw [suffix] at compact
  rcases named with rfl | rfl
  all_goals
    simp only [load, CurveLoad.raw, read, compact, bind, Option.bind_some]
    apply Option.Rel.some
    exact ⟨suffix', ⟨live',good.2⟩, rfl⟩

theorem load_eq (e : Env σ) (s : State σ) (f : ExecFrame) (pc : Nat) (enc : CurveLoad.Encoding)
    (tail : Bytes) {max budget : Nat} (good : Valid e s max budget) (small : budget < 2^32)
    (input : s.code.unread e.program = enc.bytes ++ tail) :
    Option.Rel (PolicyExec.Post e tail max budget) (load e s)
      (policy e.ctx f pc 0 (0x23 :: enc.bytes) (view e s)) := by
  cases enc with
  | secp => exact named_eq e s f pc 0 (.inl rfl) tail good input
  | p521 => exact named_eq e s f pc 1 (.inr rfl) tail good input
  | explicit width fields nz len =>
    change s.code.unread e.program = (width :: fields) ++ tail at input
    have notZero : width.toNat ≠ 0 := fun h => nz (UInt8.toNat_inj.mp h)
    obtain ⟨_, live, suffix⟩ := BaseValue.advance good.1 input
    change (s.code.skip 1).unread e.program = fields ++ tail at suffix
    have fits : fields.length ≤ (s.code.skip 1).len - (s.code.skip 1).pos := by
      rw [← Reader.unread_length live, suffix]; simp
    have done_ := Reader.skip_live live fits
    have rest := Reader.unread_skip (s.code.skip 1) fields.length e.program
    rw [suffix, List.drop_left] at rest
    rw [load, CurveLoad.raw_explicit _ _ _ _ good.1 width fields tail nz len input]
    change Option.Rel _ _ (loadDomain (view e s) (width :: fields))
    simp only [loadDomain, notZero, ↓reduceIte, len, beq_self_eq_true, Bool.and_true]
    have price : units (1 + 6 * width.toNat) + 4 * units width.toNat ^ 2 = CurveLoad.cost width := rfl
    rw [price]
    by_cases ok : width.toNat ≤ 66
    · simp only [ok, decide_true, guard, if_true, bind, pure, Option.bind_some]
      have charged := PolicyExec.pay_eq e s (CurveLoad.cost width) good small
      generalize debit : Charge.debit (CurveLoad.cost width) s.work = dw
      cases dw with
      | none =>
        have no := Charge.debit_eq (CurveLoad.cost width) s.work
        rw [debit] at no
        split at no <;> contradiction
      | some pair =>
        obtain ⟨accepted,w⟩ := pair
        simp only [PolicyExec.pay, debit, bind, Option.bind_some] at charged
        cases accepted <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_some] at charged ⊢
        · cases spec : (view e s).debit (CurveLoad.cost width) <;> rw [spec] at charged
          · by_cases lead : fields.head? = some 0 <;> simp [lead, failure]
          · cases charged
        · cases spec : (view e s).debit (CurveLoad.cost width) <;> rw [spec] at charged
          · cases charged
          · cases charged with
            | some post =>
              obtain ⟨valid,rfl⟩ := post
              by_cases lead : fields.head? = some 0
              · obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp lead
                simp [CCrypto.zeroLeadingField_rejected, Curves.reference, failure]
              · cases eq : validDomain width.toNat fields <;> simp [lead, eq, Curves.reference, failure]
                exact ⟨by simpa [len] using rest, ⟨by simpa [len] using done_, valid.2⟩, rfl⟩
    · simp [ok, guard, failure]

end RegScript.CSource.CurveExec
