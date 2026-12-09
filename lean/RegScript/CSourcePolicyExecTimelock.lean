import RegScript.PolicyNumberMinimal
import RegScript.CSourcePolicyExecNumber
import RegScript.CSourcePolicyExecSign
import RegScript.CSourcePolicyExecCursor
import RegScript.CTimelock

namespace RegScript.CSource.PolicyExec.Timelock
open VM MixedExec

private structure Format where
  bytes : Nat
  magnitudeMask : Nat
  signMask : Nat
  signBit : Nat
  threshold : Nat
  version : Nat
  disable : Nat
  clock : Nat
  unitsMask : Nat

private def Format.lines (p : Format) (one one32 max32 : String) : List String := [
  "static _Bool timelock(const RsVerifier *v, unsigned int mode, RsSpan param) {",
  "    uint64_t amount;",
  s!"    if (param.len > {p.bytes})", "        return 0;",
  s!"    if (param.len && (param.data[param.len - 1] & {p.magnitudeMask}) == 0 && (param.len == 1 || !(param.data[param.len - 2] & {p.signMask})))",
  "        return 0;",
  s!"    if (!word(param, &amount) || (amount & ({one} << {p.signBit})))", "        return 0;",
  "    uint32_t s = v->sequence;",
  s!"    const uint32_t threshold = {p.threshold};",
  "    switch (mode) {",
  "      case P_ABS_HEIGHT:",
  s!"        return s != {max32} && amount <= v->lock_time && v->lock_time < threshold;",
  "      case P_ABS_TIME:",
  s!"        return s != {max32} && threshold <= amount && amount <= v->lock_time;",
  "      case P_REL_BLOCKS:",
  "      case P_REL_TIME512:",
  s!"        return v->version >= {p.version} && !(s & ({one32} << {p.disable})) && ((s >> {p.clock}) & 1) == (unsigned int)(mode == P_REL_TIME512) && amount <= (s & {p.unitsMask});",
  "      default:", "        return 0;", "    }", "}"]

private def format : {p : Format // ["(1ULL)", "(1UL)", "1ULL", "1UL"].any (fun one =>
    ["(1U)", "1U"].any fun one32 => ["4294967295U", "(4294967295U)"].any fun max32 =>
      cHandlerLines! "policy.c" "timelock" == p.lines one one32 max32) = true} :=
  ⟨⟨5,127,128,63,500000000,2,31,22,65535⟩,by decide +kernel⟩

private def minimal (bs : Bytes) :=
  match bs.reverse with
  | [] => true
  | top :: rest => (top &&& format.val.magnitudeMask.toUInt8) != 0 ||
      rest.head?.any (fun b => (b &&& format.val.signMask.toUInt8) != 0)

private theorem minimal_eq (bs : Bytes) : minimal bs = PolicyNumber.minimal bs := by
  have tab : ∀ i : Fin 256, ((i.val.toUInt8 &&& 127) != 0) = (i.val % 128 != 0) ∧
      ((i.val.toUInt8 &&& 128) != 0) = decide (128 ≤ i.val) := by decide +kernel
  have same (b : UInt8) := tab ⟨b.toNat,b.toNat_lt⟩
  unfold minimal PolicyNumber.minimal
  cases bs.reverse with
  | nil => rfl
  | cons t rem =>
    change ((t &&& 127) != 0 || rem.head?.any (fun b => (b &&& 128) != 0)) = _
    have first : ((t &&& 127) != 0) = (t.toNat % 128 != 0) := by simpa using (same t).1
    rw [first]
    cases rem with
    | nil => rfl
    | cons b more =>
      have high : ((b &&& 128) != 0) = decide (128 ≤ b.toNat) := by simpa using (same b).2
      simp [high]

private def amount (bs : Bytes) : Option UInt64 := do
  guard (bs.length ≤ format.val.bytes)
  guard (minimal bs)
  let w ← Number.decode bs
  guard ((w &&& (1 <<< format.val.signBit.toUInt64)) = 0)
  return w

private theorem amount_eq (bs : Bytes) : amount bs = CTimelock.amountBits bs := by
  unfold amount CTimelock.amountBits
  rw [minimal_eq,Number.decode_eq]
  change (do guard (bs.length ≤ 5); guard (PolicyNumber.minimal bs); let w ← CPolicyWord.decodeBits bs
             guard ((w &&& (1 <<< (63 : UInt64))) = 0); return w) = _
  cases got : CPolicyWord.decodeBits bs with
  | none => simp [guard]
  | some w =>
    have eq := CPolicyWord.decode_eq bs
    rw [got] at eq
    have dec : PolicyNumber.decode bs = CPolicyArithmetic.signed w := by
      unfold PolicyNumber.int64 at eq
      simp only [Option.map_some, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at eq
      exact eq.choose_spec.2.choose_spec.2
    have canon : PolicyNumber.minimal bs = true ↔ CPolicyEncode.encodeBits w = bs := by
      rw [PolicyNumber.minimal_iff,dec,CPolicyEncode.encode_signed]
    have pos : (w &&& (1 <<< (63 : UInt64)) = 0) ↔ CPolicyEncode.negative w = false := by
      have bit := Sign.negative w
      change (w &&& (1 <<< (63 : UInt64)) != 0) = CPolicyEncode.negative w at bit
      rw [← bit]; simp
    by_cases width : bs.length ≤ 5
    · by_cases normalized : PolicyNumber.minimal bs = true <;>
        cases neg : CPolicyEncode.negative w <;> simp_all [guard, failure]
    · simp [guard,width,failure]

private def version (ctx : Context) := (ctx.version % (2^32)).toNat.toUInt32

private def allows (kind : UInt8) (ctx : Context) (w : UInt64) :=
  if kind.toNat = cEnumValue! "P_ABS_HEIGHT" then
    ctx.sequence != 0xffffffff && w ≤ ctx.lockTime.toUInt64 && ctx.lockTime < format.val.threshold.toUInt32
  else if kind.toNat = cEnumValue! "P_ABS_TIME" then
    ctx.sequence != 0xffffffff && format.val.threshold.toUInt64 ≤ w && w ≤ ctx.lockTime.toUInt64
  else if kind.toNat = cEnumValue! "P_REL_BLOCKS" || kind.toNat = cEnumValue! "P_REL_TIME512" then
    version ctx ≥ format.val.version.toUInt32 &&
    (ctx.sequence &&& (1 <<< format.val.disable.toUInt32)) == 0 &&
    ((ctx.sequence >>> format.val.clock.toUInt32) &&& 1) == (if kind.toNat = cEnumValue! "P_REL_TIME512" then 1 else 0) &&
    w ≤ (ctx.sequence &&& format.val.unitsMask.toUInt32).toUInt64
  else false

private theorem fields (s : UInt32) :
    ((s &&& ((1 : UInt32) <<< (31 : UInt32))) == 0) = decide (s < 0x80000000) ∧
    ((s >>> 22) &&& 1).toNat = (s / 4194304 % 2).toNat ∧ (s &&& 65535) = s % 65536 := by
  refine ⟨?_, ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,← UInt32.toNat_inj,UInt32.lt_iff_toNat_lt]
    change s.toNat &&& 2^31 = 0 ↔ s.toNat < 2147483648
    have low := Nat.and_mod_two_pow (a := s.toNat) (b := 2^31) (n := 31)
    have high := Nat.and_div_two_pow (a := s.toNat) (b := 2^31) (n := 31)
    have cap := s.toNat_lt
    simp only [show (2^31 : Nat) = 2147483648 from rfl] at *
    by_cases h : s.toNat < 2147483648
    · have div : s.toNat / 2147483648 = 0 := by omega
      simp [div] at low high; omega
    · have div : s.toNat / 2147483648 = 1 := by omega
      simp [div] at low high; omega
  · simp [UInt32.toNat_and,UInt32.toNat_shiftRight,UInt32.toNat_mod,UInt32.toNat_div,Nat.shiftRight_eq_div_pow]
  · apply UInt32.toNat_inj.mp
    exact Nat.and_two_pow_sub_one_eq_mod s.toNat 16

private theorem allows_eq (m : CTimelock.Mode) (ctx : Context) (w : UInt64) :
    allows m.op ctx w = CTimelock.allowed m.op (version ctx) ctx.lockTime ctx.sequence w := by
  obtain ⟨disable, clock, value⟩ := fields ctx.sequence
  have bit : (ctx.sequence >>> 22 &&& 1) = (ctx.sequence / 4194304 % 2) := UInt32.toNat_inj.mp clock
  have zero : ((ctx.sequence / 4194304 % 2) == 0) = (!((ctx.sequence / 4194304 % 2) == 1)) := by
    apply Bool.eq_iff_iff.mpr
    simp [← UInt32.toNat_inj, UInt32.toNat_mod,UInt32.toNat_div]
  cases m <;> simp [CTimelock.Mode.op,allows,format,CTimelock.allowed,disable,bit,value,zero]

def call (e : Env σ) (s : State σ) (ord : Option UInt8) (kind : UInt8) :=
  withOperand e.fetch e s ord fun v next => do
    let w ← amount (v.bytes s.cells.memory)
    guard (allows kind e.ctx w)
    return next

theorem call_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (m : CTimelock.Mode)
    (frame : ExecFrame) (pc : Nat) (sel : UInt8) (tail : Bytes) {max budget : Nat}
    (good : Valid e s max budget) (input : s.code.unread e.program = sel :: tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail max budget) (call e s ord m.op)
      (policy e.ctx frame pc 0 [m.op,sel] (view e s)) := by
  have ver : (e.ctx.version % (2^32)).toNat = (version e.ctx).toNat := by
    unfold version
    rw [UInt32.toNat_ofNat_of_lt' (by change _ < 2^32; omega)]
  rw [CTimelock.raw_step _ _ _ _ _ _ _ ver, ← ordinal]
  unfold call
  apply withOperand_eq _ _ _ _ e.sized good input
  intro r v bs suffix valid _ val size
  simp only [val,amount_eq]
  cases result : CTimelock.amountBits bs with
  | none => exact .none
  | some w =>
    simp only [bind,Option.bind_some,allows_eq]
    cases permitted : CTimelock.allowed m.op (version e.ctx) e.ctx.lockTime e.ctx.sequence w with
    | false => exact .none
    | true => exact .some ⟨suffix,valid,rfl⟩

theorem call_span (e : Env σ) (s : State σ) (ord : Option UInt8) (kind : UInt8) :
    KeepsSpan s (call e s ord kind) := by
  apply keepsOperand
  intro a out
  apply keepBind
  intro w
  apply keepBind
  intro _
  intro t eq
  cases eq
  rfl

end RegScript.CSource.PolicyExec.Timelock
