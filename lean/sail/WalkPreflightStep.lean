import WalkPreflightOperands
import WalkIfScan

/-! One packed walk_step call, from its ABI entry through the caller
  return. Cover all header values and every exhausted range. Preserve
  the exact successor state and grammar validity on WALK_MORE. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

structure Code (text bytes : List Nat) (addr start : Nat) : Prop
    extends FlatCode text bytes addr start where
  branch : ∃ byte compact, Conditional.Reader text start byte compact
  continuations : Continuations text start

def Reply (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) (wire : List UInt8) : Wire.PreflightResult ⊕ State → Prop
  | .inl .malformed => ∃ a, Status text domain s v pc a 0 ∧ ScanChanges v a m
  | .inl .complete => ∃ a, Status text domain s v pc a 1 ∧ ScanChanges v a m
  | .inl .marker => ∃ a, Status text domain s v pc a 2 ∧ ScanChanges v a m
  | .inr next => Valid wire.length next ∧ Advances text domain s v pc m next

variable {domain : Nat → Prop} {v w : Registers} {pc p len pos start d addr : Nat}
  {s : Cpu} {m a : RAM} {wire bs : List UInt8} {fs : List Native.Scan.Saved}
  {dir : ReleaseControl.Directory} {current : Option Nat} {b : UInt8}
  {text bytes : List Nat}
variable {result : Wire.PreflightResult ⊕ State}

theorem ofOperand (done : OperandReply text domain s v pc p m wire result) :
    Reply text domain s v pc m wire result := by
  obtain ⟨a, same, out⟩ := done
  cases result with
  | inl status =>
    cases status <;> first | contradiction | exact ⟨a, out, same.scanChanges⟩
  | inr next => exact ⟨out.2.1, a, out.1, out.2.2.1, same.scanChanges⟩

theorem ofControl (done : ScanReply text domain s v pc m result ∧
    ∀ next, result = .inr next → Valid wire.length next) :
    Reply text domain s v pc m wire result := by
  obtain ⟨out, valid⟩ := done
  cases result with
  | inl status => cases status <;> first | contradiction | exact out
  | inr next => exact ⟨valid next rfl, out⟩

theorem Code.header (code : Code text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (b::bs))
    (scan : v 11 = 1) (pool : d ≠ 0) (rom : Constants domain v addr bytes m)
    (fields : Bank.Bindings domain v m d dir.cursorBanks)
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (stack : Stack domain v) (fits : len < 2^32) (nonnull : p ≠ 0)
    (ordinals : Ordinals v) (mapped : Mapped domain 1 (v 10+72))
    (calls : isCall b → CallData domain v m start p len d b bs dir current) :
    Reply text domain s v pc m wire ((grammar dir current).step wire ⟨pos, len, fs⟩) := by
  have active : v 11 ≠ 0 := by omega
  have bound : v 10+360 ≤ 2^64 := fields.pool.fits
  have field := fields.pool.mapped
  have pointer : readLE (consumed v len b bs m) 8 (v 10+352) = d :=
    fields.pool.read h.consumedOutside
  by_cases loop : b = 0x50
  · subst b
    obtain ⟨_, repeatCode⟩ := code.loop
    have out := repeatCode.preflight code.headers entry ram h stack ordinals input active
      bound field pointer (fun _ => ⟨rom.toRodata, rom.protectedTable⟩) mapped fits
      state ok wireAt (grammar dir current) dir current (fun _ => rfl)
    dsimp only at out
    rw [if_neg pool] at out
    exact ofControl out
  by_cases branch : b = 0x53
  · subst b
    obtain ⟨_, _, reader⟩ := code.branch
    exact ofControl (reader.preflight code.headers entry ram h stack apart input active bound
      field pointer pool rom fits state ok wireAt (grammar dir current) dir current rfl)
  exact ofOperand (code.toFlatCode.preflight entry ram h input scan pool rom fields state ok
    wireAt apart nonnull loop branch calls)

theorem Code.step (code : Code text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (Native.rangeBytes wire pos len))
    (scan : v 11 = 1) (pool : d ≠ 0) (rom : Constants domain v addr bytes m)
    (fields : Bank.Bindings domain v m d dir.cursorBanks)
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (apart : v 12+472 ≤ v 2-256 ∨ v 2 ≤ v 12)
    (stack : Stack domain v) (fits : len < 2^32) (nonnull : p ≠ 0)
    (ordinals : Ordinals v) (mapped : Mapped domain 1 (v 10+72))
    (calls : ∀ b bs, Native.rangeBytes wire pos len = b::bs → isCall b →
      CallData domain v m start p len d b bs dir current) :
    Reply text domain s v pc m wire ((grammar dir current).step wire ⟨pos, len, fs⟩) := by
  cases wireAt : Native.rangeBytes wire pos len with
  | nil =>
    rw [wireAt] at input
    have eq : len = pos := input.pos.symm.trans state.cursor
    subst pos
    have cont := code.continuations.preflight (grammar dir current) wire entry ram h input stack
      (by omega) state ok
    cases move : (grammar dir current).step wire ⟨len, len, fs⟩ with
    | inl status =>
      rw [move] at cont
      cases status <;> try contradiction
      obtain ⟨t, abi, one, hit⟩ := cont
      exact ⟨_, ⟨_, t, abi, one, hit⟩, ScanChanges.spills h⟩
    | inr next =>
      rw [move] at cont
      exact cont
  | cons b bs =>
    rw [wireAt] at input
    exact code.header entry ram h input scan pool rom fields state ok wireAt apart stack fits
      nonnull ordinals mapped (calls b bs wireAt)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
