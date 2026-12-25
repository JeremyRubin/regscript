import ExecPolicyScriptEncodeTail

/-! Follow all magnitude bytes, retaining the borrowed prefix.
  The number of remaining bytes bounds the induction, including
  when the final byte needs a separate sign. -/
namespace RegScript.RV64.SailProof.PolicyOp.ScriptEncode

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open VM.CPolicyEncode

variable {domain : Nat → Prop} {s : Cpu} {w t : Registers} {m a : RAM}
  {text : List Nat} {site pc fuel dst n d : Nat} {x : UInt64}

private theorem Code.digits (code : Code (loadLinked text 0) site)
    (image : Link.Image text) (hit : Link.AtPC text domain s fuel (site+6) w m)
    (link : w 1 = address pc) (fits : address pc < 2^64)
    (room : dst+9 < 2^64) (mapped : Mapped domain 9 dst)
    (count : w 10 = n) (arg : w 11 = x.toNat) (ptr : w 12 = dst)
    (digit : w 13 = d) {k : Nat} (space : n+k = 8) (left : 0 < k) (bound : d < 256^k) :
    Output text domain s w pc m dst n (PolicyNumber.encodeMagnitude d (VM.CPolicyEncode.negative x)) := by
  induction k generalizing w m fuel n d with
  | zero => omega
  | succ k ih =>
    let z := storeLE m 1 (dst+n) d.toUInt8.toNat
    let u := next rv w
    have kept : Preserved w u := by
      unfold u next
      iterate 2 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
      exact .put_reg _ _ _ rfl
    have size : u 10 = n+1 := by
      change rv.plus (w 10) 1 = _
      rw [count]
      exact Nat.mod_eq_of_lt (by omega)
    have shift : u 13 = d/256 := by
      change w 13 >>> 8 = _
      rw [digit, Nat.shiftRight_eq_div_pow]
    have step : Link.AtPC text domain s (fuel+5)
        (if d < 256 then site+11 else site+6) u z := by
      apply hit.then_segment image (by decide)
      rw [code.loop]
      change Link.Reaches _ (.write 1 (rv.plus (rv.plus (w 12) (w 10)) 0) (rv.byte (w 13))
        (if u 13 ≠ 0 then _ else _)) _ _
      rw [ptr, count, digit, shift,
        show rv.plus dst n = dst+n from Nat.mod_eq_of_lt (by omega),
        show rv.plus (dst+n) 0 = dst+n from Nat.mod_eq_of_lt (by omega)]
      refine Link.Reaches.store (show rv.byte d = d.toUInt8.toNat from rfl) ?_
      split
      · rw [if_neg (show ¬d < 256 by omega)]
        exact .tail _ _ _ _
      rw [if_pos (show d < 256 by omega)]
      exact .tail _ _ _ _
    by_cases final : d < 256
    · rw [if_pos final] at step
      exact (code.lastDigit image step ((kept _ rfl).trans link) fits room mapped
        (by omega) size arg ptr final).before kept
    rw [if_neg final] at step
    rw [Nat.pow_succ] at bound
    have remain : 0 < k := by
      by_cases zero : k = 0
      · rw [zero, Nat.pow_zero] at bound
        omega
      omega
    have tail := ih step ((kept _ rfl).trans link) size arg ptr shift (by omega) remain
      (by omega)
    rw [PolicyNumber.encodeMagnitude.eq_def]
    dsimp only
    simp only [if_neg (show ¬d < 128 by omega), if_neg final]
    exact tail.prepend kept mapped (by omega)

private theorem initial.fields (op : Alu) (w : Registers) :
    let u := initial op w
    Preserved w u ∧ u 10 = op.plus 0 0 ∧ u 11 = w 11 ∧ u 12 = op.plus (w 10) 0 ∧
      u 13 = op.minus (op.xor (w 11) (srai (w 11) 63)) (srai (w 11) 63) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  unfold initial
  iterate 4 refine Preserved.trans ?_ (.put_reg _ _ _ rfl)
  exact .put_reg _ _ _ rfl

private theorem Code.magnitudeBytes (code : Code (loadLinked text 0) site)
    (image : Link.Image text) (enter : Link.AtPC text domain s fuel (site+6) (initial rv w) m)
    (link : w 1 = address pc) (fits : address pc < 2^64)
    (room : dst+9 < 2^64) (mapped : Mapped domain 9 dst)
    (arg : w 11 = x.toNat) (ptr : w 10 = dst) :
    Output text domain s w pc m dst 0
      (PolicyNumber.encodeMagnitude (magnitude x).toNat (VM.CPolicyEncode.negative x)) := by
  obtain ⟨kept, size, value, dstReg, mag⟩ := initial.fields rv w
  rw [ptr, show rv.plus dst 0 = dst from Nat.mod_eq_of_lt (by omega)] at dstReg
  rw [arg, magnitudeValue] at mag
  have run := code.digits image enter ((kept _ rfl).trans link) fits room mapped (n := 0)
    size (value.trans arg) dstReg mag (k := 8) rfl (by decide) (magnitude x).toNat_lt
  exact run.before kept

private theorem Code.convert (code : Code (loadLinked text 0) site) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel site w m)
    (link : w 1 = address pc) (ptr : w 10 = dst) (arg : w 11 = x.toNat)
    (room : dst+9 < 2^64) (mapped : Mapped domain 9 dst) :
    Output text domain s w pc m dst 0 (encodeBits x) := by
  have fits : address pc < 2^64 := by
    obtain ⟨_, _, ready, _⟩ := hit
    obtain ⟨word, eq, _⟩ := ready.gprs 0
    change word.toNat = w 1 at eq
    rw [← link, ← eq]
    exact word.isLt
  have step := code.zero w
  rw [arg] at step
  unfold encodeBits
  split
  · rename_i zero
    rw [zero, UInt64.toNat_zero, if_pos rfl] at step
    have ret := (code.empty rv w).trans (finish.jump (w := put w 10 0) link fits)
    refine ⟨_, _, m, .put_reg _ 10 0 rfl, fun _ _ => rfl,
      (hit.then_tail image (by decide) step).then_tail image (by decide) ret,
      rfl, by simp; omega, ?_, ?_⟩
    · exact fun _ lo hi => False.elim (Nat.not_lt_of_ge lo hi)
    simp
  rename_i nz
  rw [if_neg (show x.toNat ≠ 0 from fun h => nz (UInt64.toNat.inj h))] at step
  have enter := (hit.then_tail image (by decide) step).then_tail image (by decide) (code.start rv w)
  rw [← chunks_eq]
  exact code.magnitudeBytes image enter link fits room mapped arg ptr

private theorem Output.complete {bs : List UInt8} (run : Output text domain s w pc m dst 0 bs) :
    ∃ n t a, Preserved w t ∧ (∀ i, i < dst ∨ dst+9 ≤ i → a i = m i) ∧
      Link.AtPC text domain s n pc t a ∧ t 10 = bs.length ∧ SourceOp.Borrow domain a dst bs := by
  simpa only [Output, Nat.zero_add, Nat.add_zero] using run

theorem Code.run (code : Code (loadLinked text 0) site) (image : Link.Image text) :
    Unpack.Encode text site := by
  intro domain s fuel w m pc dst x hit link ptr arg room mapped
  exact (code.convert image hit link ptr arg room mapped).complete

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.PolicyOp.ScriptEncode
