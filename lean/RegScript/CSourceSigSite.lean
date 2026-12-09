import RegScript.CSourceBaseValue
import RegScript.CSourcePolicyExecEffects
import RegScript.CSigSite

namespace RegScript.CSource.SigSite
open VM MixedExec

private structure Scalar where
  bytes : Nat
  shift : Nat

private def Scalar.lines (s : Scalar) : List String := [
  "    } else {",
  "        RsSpan value;",
  s!"        if (!rs_source(m, selector, &value) || value.len > {s.bytes})",
  "            return 0;",
  "        for (size_t i = 0; i < value.len; ++i)",
  s!"            site = (site << {s.shift}) | value.data[i];",
  "    }",
  "    rs_select_site(m, site);", "    return 1;", "}"]

private def imported : {s : Scalar // (cFunctionLines! "signature_site").drop 21 = s.lines} :=
  ⟨⟨4, 8⟩, by decide +kernel⟩

private def appendByte (w : UInt32) (b : UInt8) : UInt32 :=
  (w <<< imported.val.shift.toUInt32) ||| b.toUInt32

private theorem append_eq : appendByte = CSigSite.appendByte := by
  funext w b
  change (w <<< 8) ||| b.toUInt32 = w * 256 + b.toUInt32
  have low : b.toNat < 2^8 := b.toNat_lt
  have small : b.toNat < 2^32 := by omega
  have packed := congrArg (fun n => n % 2^32) (Nat.shiftLeft_add_eq_or_of_lt low w.toNat)
  simp only [Nat.or_mod_two_pow, Nat.mod_eq_of_lt small, Nat.shiftLeft_eq] at packed
  apply UInt32.toNat_inj.mp
  simpa [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_add, UInt32.toNat_mul,
    Nat.shiftLeft_eq, Nat.mod_add_mod] using packed.symm

private theorem select_valid {e : Env σ} {s : State σ} {max budget : Nat}
    (valid : Valid e s max budget) (site : UInt32) :
    Valid e {s with cache := Sighash.select s.cache site} max budget ∧
    view e {s with cache := Sighash.select s.cache site} = {view e s with site := site.toNat} := by
  obtain ⟨rc, rs, own, backed, balance, agrees⟩ := valid
  have eq := Sighash.select_view s.cache site
  refine ⟨⟨rc, rs, own, backed, balance, eq ▸ Native.DigestCache.select_agrees agrees site⟩, ?_⟩
  have selected := congrArg Native.DigestCache.site eq
  have selected' : (Sighash.select s.cache site).site = site := by
    by_cases same : site = s.cache.site
    · subst site; simpa [Native.DigestCache.select] using selected
    · simpa [Sighash.Cache.view, Native.DigestCache.select, same] using selected
  simp only [view, BaseExec.machine, Native.Store.view, selected']

/-- Decode the non-layout form of signature_site. The selector borrows a
resident or constant operand, including the ordinal byte in a REPEAT. -/
def scalar (e : Env σ) (s : State σ) (ord : Option UInt8) : Option (State σ) := do
  let (sel, code) ← Reader.byte? e.program s.code
  guard (sel.toNat ≠ cEnumValue! "SIGSITE_HERE" ∧ sel.toNat ≠ cEnumValue! "SIGSITE_SAVE")
  let v ← Operand.source e.fetch e.layout s.cells.memory ord sel
  let bytes := v.bytes s.cells.memory
  guard (bytes.length ≤ imported.val.bytes)
  return {s with code, cache := Sighash.select s.cache (bytes.foldl appendByte 0)}

theorem scalar_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (f : ExecFrame) (pc : Nat)
    (sel : UInt8) (direct : sel ≠ 0xff) (save : sel ≠ 0xfe) (tail : Bytes)
    {max budget : Nat} (good : Valid e s max budget) (input : s.code.unread e.program = sel :: tail)
    (ordinal : f.ordinals.head? = ord.map UInt8.toNat) :
    Option.Rel (PolicyExec.Post e tail max budget) (scalar e s ord)
      (policy e.ctx f pc 0 [0x1b, sel] (view e s)) := by
  obtain ⟨read, live, suffix⟩ := BaseValue.advance good.1 input
  have regular : sel.toNat ≠ 255 ∧ sel.toNat ≠ 254 := ⟨fun h => direct (UInt8.toNat_inj.mp h),
    fun h => save (UInt8.toNat_inj.mp h)⟩
  have result := Operand.source_eq e.fetch e.d e.sized e.layout s.cells _ good.2.2.1.choose_spec good.2.2.2.1
    {s.base with
      work := s.work.remaining.toNat, site := s.cache.site.toNat, stream := s.stream.unread e.witness} ord sel
  change Option.Rel _ _ ((view e s).source (ord.map UInt8.toNat) sel) at result
  rw [CSigSite.scalar_step _ _ _ _ _ direct]
  simp only [scalar, read, ordinal, bind, Option.bind_some, guard, pure, imported,
    append_eq]
  rw [if_pos regular]
  simp only [Option.bind_some]
  generalize ha : Operand.source e.fetch e.layout s.cells.memory ord sel = a at result ⊢
  generalize hb : (view e s).source (ord.map UInt8.toNat) sel = b at result ⊢
  cases result with
  | none => exact .none
  | @some v bytes read =>
    simp only [Option.bind_some, read.2]
    by_cases fits : bytes.length ≤ 4
    · simp only [fits, if_true, Option.bind_some]
      have valid : Valid e {s with code := s.code.skip 1} max budget := ⟨live,good.2⟩
      have after := select_valid valid (bytes.foldl CSigSite.appendByte 0)
      exact .some ⟨suffix, after.1, after.2⟩
    · simp [fits, failure]

theorem scalar_span (e : Env σ) (s : State σ) (ord : Option UInt8) {next}
    {max : Nat} (live : s.code.Live e.program max) (ran : scalar e s ord = some next) :
    next.code.toSpan = s.code.toSpan := by
  unfold scalar at ran
  simp only [bind, Option.bind_eq_some_iff, Prod.exists, pure, Option.some.injEq] at ran
  obtain ⟨sel, code, read, _, _, v, _, _, _, rfl⟩ := ran
  rw [PolicyRead.byte_step live] at read
  simp [Option.map_eq_some_iff] at read
  obtain ⟨_, _, _, rfl⟩ := read
  rfl

end RegScript.CSource.SigSite
