import RegScript.CSourceExecState
import RegScript.CSourceBaseHashPath
import RegScript.CSourceVerifyEqual
import RegScript.CSourceBaseValueSlice
import RegScript.CSourceBaseValueSum
import RegScript.CSourceBaseValueDigits
import RegScript.CSourceBaseValueJoin
import RegScript.CSourceBaseValueJoinBits

namespace RegScript.CSource.MixedExec
open VM CellWrite

/-- Dispatch the physical operand reader through the production base switch. -/
def body (e : Env σ) (s : State σ) (header : UInt8) (ord : Option UInt8) : Option (State σ) :=
  let (family, dst) := ScanHeader.baseArgs header
  match BaseExec.route family with
  | .read => (BaseExec.read e.p e.layout e.program e.witness dst s.toState).map
      fun next => {s with toState := next}
  | .helper .sighash => (Sighash.call (BorrowedWrite.write e.p e.layout s.cells) e.host dst e.program
      s.code s.work s.cache).map fun (code, work, cache, cells) => {s with code, work, cache, cells}
  | .helper (.hash op) => match HashExec.route op with
    | some .path => HashExec.path e s ord dst
    | some .vector => HashExec.vector e s ord dst
    | some .chain => HashExec.chain e s ord dst
    | none => none
  | .helper .join => BaseValue.join e s ord dst
  | .helper .joinBits => BaseValue.joinBits e.fetch e s ord dst
  | .helper .digits => BaseValue.digits e.fetch e s ord dst
  | .helper .slice => BaseValue.slice e s ord dst
  | .helper .sumAbs => BaseValue.sumAbs e.fetch e s ord dst
  | .helper .verifyEqual => (VerifyEqual.call e.abi e.fetch e.layout s.cells ord dst e.program
      s.code s.work).map fun (code, work) => {s with code, work}
  | _ => none

abbrev Family (header : UInt8) := header.toNat / 16 = 0 ∨ header.toNat / 16 = 13

private theorem sig_effect {e : Env σ} {s : State σ} {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (faithful : ∀ site f, (e.host site f).map Subtype.val = e.ctx.sighash site.toNat f)
    {header n : UInt8} {tail : Bytes} (code : s.code.unread e.program = n :: tail)
    {r w c cells} (got : ResidentSighash.call e.p e.layout s.cells e.host header e.program
      s.code s.work s.cache = some (r,w,c,cells)) :
    r.unread e.program = tail ∧ Valid e {s with code := r, work := w, cache := c, cells := cells}
      sizeMax budget := by
  obtain ⟨rc, rs, ⟨free, owns⟩, resident, balance, agrees⟩ := good
  have byte := Reader.byte_spec rc
  rw [code] at byte
  change ((Reader.byte? e.program s.code).bind fun (flag, rest) =>
    (Charge.debit 25 s.work).bind fun (ok, paid) => (guard ok : Option Unit).bind fun _ =>
    (Sighash.lookup e.host s.cache flag).bind fun (digest, next) =>
    (BorrowedWrite.write e.p e.layout s.cells (header.toNat % 16) (digest.val.take 32)).bind fun target =>
    some (rest, paid, next, target)) = some (r,w,c,cells) at got
  simp only [Option.bind_eq_some_iff, Prod.exists] at got
  obtain ⟨flag, rest, rb, ok, paid, charged, _, continued, digest, next, fetched, target, written, eq⟩ := got
  cases Option.some.inj eq
  obtain ⟨rfl, rLive, endCode⟩ : flag = n ∧ r.Live e.program sizeMax ∧ r.unread e.program = tail :=
    by simpa [rb] using byte
  have okPaid : ok = true := by cases ok <;> simp_all [guard, failure]
  subst ok
  have sufficient : 25 ≤ s.work.remaining.toNat := by
    by_cases funded : 25 ≤ s.work.remaining.toNat
    · exact funded
    · simp [Charge.debit_eq, Nat.lt_of_not_ge funded] at charged
  obtain ⟨after, charged', spent, remaining⟩ :=
    Charge.debit_accounting s.work 25 (by omega) sufficient
  rw [charged] at charged'
  cases charged'
  have cache := Sighash.lookup_view e.host e.ctx faithful s.cache flag
  rw [fetched] at cache
  have agree := Native.DigestCache.fetch_agrees agrees cache.symm
  have inputs : BorrowedWrite.Live (digest.val.take 32) ⟨some 0, (digest.val.take 32).length⟩ :=
    by simp [BorrowedWrite.Live]
  obtain ⟨owned, res⟩ := BorrowedWrite.preserves owns resident inputs written
  exact ⟨endCode, rLive, rs, ⟨_, owned⟩, res, by change w.spent.toNat + w.remaining.toNat = budget; omega, agree⟩

theorem byte_body_reader (e : Env σ) (s : State σ) (h n : UInt8) (ord : Option UInt8)
    (family : Family h) {max : Nat} (live : s.code.Live e.program max) (tail : Bytes)
    (input : s.code.unread e.program = n :: tail) {out} (ran : body e s h ord = some out) :
    out.code = s.code.skip 1 := by
  obtain ⟨read, _, _⟩ := BaseValue.advance live input
  rcases family with f | f
  · have route : BaseExec.route (h.toNat / 16) = .read := by rw [f]; rfl
    simp only [body, ScanHeader.baseArgs_eq, route, Option.map_eq_some_iff, BaseExec.read, read,
      bind, pure, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at ran
    grind
  · have route : BaseExec.route (h.toNat / 16) = .helper .sighash := by rw [f]; rfl
    simp only [body, ScanHeader.baseArgs_eq, route, Option.map_eq_some_iff, Sighash.call, read,
      bind, pure, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.exists,
      Prod.mk.injEq] at ran
    grind

/-- One physical instruction re-establishes all the invariants consumed
by either next instruction, including the cached digest and its site. -/
theorem byte_body_eq (e : Env σ) (s : State σ) (header n : UInt8) (tail : Bytes)
    (family : Family header) {sizeMax budget : Nat} (good : Valid e s sizeMax budget)
    (small : budget < 2^32) (code : s.code.unread e.program = n :: tail)
    (faithful : ∀ site f, (e.host site f).map Subtype.val = e.ctx.sighash site.toNat f)
    (ord : Option UInt8) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧
      Valid e next sizeMax budget ∧ view e next = vm)
      (body e s header ord) (base e.ctx (ord.map UInt8.toNat) header [n] (view e s)) := by
  obtain ⟨rc, rs, ⟨free, owns⟩, resident, balance, agrees⟩ := good
  obtain read | sig := family
  · have selected : BaseExec.route (header.toNat / 16) = .read := by rw [read]; rfl
    have eq := BaseExec.read_eq (fun _ _ _ => none) e.p e.d e.layout s.toState free owns resident
      e.program e.witness rc rs e.ctx (ord.map UInt8.toNat) {s.base with work := s.work.remaining.toNat, site := s.cache.site.toNat} header read
    rw [code] at eq
    simp only [BaseExec.call, selected] at eq
    unfold body
    simp only [ScanHeader.baseArgs_eq, selected]
    cases ran : BaseExec.read e.p e.layout e.program e.witness (header.toNat % 16) s.toState with
    | none =>
      simp only [ran, Option.map_none, bind, pure] at eq
      cases h : base e.ctx (ord.map UInt8.toNat) header [n] (view e s) with
      | none => exact .none
      | some v => change _ = some v at h; simp only [view] at h; rw [h] at eq; contradiction
    | some next =>
      obtain ⟨rc', rs', own, res⟩ := BaseExec.read_preserves owns resident rc rs ran
      have rel : (some (next.code.unread e.program,
          BaseExec.machine e.d e.layout e.witness {s.base with work := s.work.remaining.toNat, site := s.cache.site.toNat} next)) =
        ((base e.ctx (ord.map UInt8.toNat) header [n] (view e s)).map (fun v => (tail, v))) := by
        rw [ran] at eq
        simpa only [Option.map_some, bind, pure, Option.map_eq_bind, Option.bind_some, Function.comp_def, view] using eq
      cases op : base e.ctx (ord.map UInt8.toNat) header [n] (view e s) with
      | none => rw [op] at rel; contradiction
      | some v =>
        rw [op] at rel
        have both := Prod.mk.inj (Option.some.inj rel)
        exact .some ⟨both.1, ⟨rc', rs', ⟨_, own⟩, res, balance, agrees⟩, both.2⟩
  · have selected : BaseExec.route (header.toNat / 16) = .helper .sighash := by rw [sig]; rfl
    have eq := ResidentSighash.base_eq e.p e.d e.layout s.cells free owns resident e.host e.ctx faithful
      {s.base with stream := s.stream.unread e.witness} (ord.map UInt8.toNat) header sig e.program s.code s.work s.cache agrees rc
      (by omega)
    rw [code] at eq
    change Option.map _ _ = base e.ctx (ord.map UInt8.toNat) header [n] (view e s) at eq
    unfold body
    simp only [ScanHeader.baseArgs_eq, selected]
    rw [← eq]
    change Option.Rel _ (Option.map _ (ResidentSighash.call e.p e.layout s.cells e.host header e.program
      s.code s.work s.cache)) _
    cases out : ResidentSighash.call e.p e.layout s.cells e.host header e.program s.code s.work s.cache with
    | none => exact .none
    | some pair =>
      rcases pair with ⟨r,w,c,cells⟩
      obtain ⟨endCode, good⟩ := sig_effect ⟨rc, rs, ⟨free, owns⟩, resident, balance, agrees⟩
        small faithful code out
      exact .some ⟨endCode, good, rfl⟩

private theorem rel_map {a : Option α} {b : Option β} {R : α → β → Prop}
    (h : Option.Rel R a b) (f : α → γ) {T : γ → β → Prop}
    (step : ∀ x y, R x y → T (f x) y) : Option.Rel T (a.map f) b := by
  cases h with
  | none => exact .none
  | some h => exact .some (step _ _ h)

/-- Equality comparisons read either a selector or an inline byte string.
On success they preserve the cells and advance past precisely the RHS. -/
theorem equal_body_eq (e : Env σ) (s : State σ) (ord : Option UInt8)
    (header : UInt8) (enc : VerifyEqual.Encoding) (tail : Bytes)
    (family : header.toNat / 16 = 12) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (input : s.code.unread e.program = enc.bytes ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧
      Valid e next sizeMax budget ∧ view e next = vm)
      (body e s header ord) (base e.ctx (ord.map UInt8.toNat) header enc.bytes (view e s)) := by
  obtain ⟨rc, rs, ⟨free, owns⟩, resident, balance, agrees⟩ := good
  let vm : Machine := {s.base with
    stream := s.stream.unread e.witness
    work := s.work.remaining.toNat, site := s.cache.site.toNat}
  have rel := VerifyEqual.call_eq e.abi e.fetch e.d e.sized e.layout s.cells ord free owns resident
    e.ctx vm header family e.program s.code enc tail rc input s.work rfl (by omega)
  change Option.Rel _ _ (base e.ctx (ord.map UInt8.toNat) header enc.bytes (view e s)) at rel
  have selected : BaseExec.route (header.toNat / 16) = .helper .verifyEqual := by rw [family]; rfl
  simp only [body, ScanHeader.baseArgs_eq, selected]
  apply rel_map rel
  rintro ⟨r, w⟩ _ ⟨live, suffix, work, rfl⟩
  exact ⟨suffix, ⟨live, rs, ⟨free, owns⟩, resident, work.trans balance, agrees⟩, rfl⟩

end RegScript.CSource.MixedExec
