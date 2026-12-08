import RegScript.Obligations
import RegScript.WireTemplate

namespace RegScript.VM

open Proof

/-- This characterizes the accepted witness and exact cost through the general
wire scanner, execution rules, and normal exit for every 20-byte digest. -/
theorem signed_iff (ctx : Context) (digest stream : Bytes) (hlen : digest.length = 20)
    (budget rem : Nat) :
    evalLeaf ctx (encodeKeyHashSignature digest) stream budget = some (.normal rem) ↔
    stream.length = 96 ∧ budget = rem + 91 ∧
    (ctx.sha256 (stream.take 32)).length = 32 ∧
    ctx.ripemd160 (ctx.sha256 (stream.take 32)) = digest ∧
    ∃ msg, ctx.sighash 0xffffffff 0 = some msg ∧ msg.length = 32 ∧
      ctx.schnorr (.named 0) (stream.take 32) (stream.drop 32) msg = true := by
  refine (leafVC_iff ctx (encodeKeyHashSignature digest) stream budget
    (· = some (.normal rem))).symm.trans ?_
  rw [leafVC, Wire.scan_signedCode digest hlen]
  simp only [Wire.signedCode, codeVC, instrVC, reduceCtorEq]
  simp [instrVC, observe_bind, observe_debit, observe_guarded, observe_guard, observe.eq_2,
    policy, base, Machine.read, Machine.write, Machine.source, finish, loadDomain,
    readCompact, schnorrParams, boolValue, hashValue, hlen]
  simp (config := { decide := true }) only [ite_true, ite_false, Nat.sub_sub]
  cases hm : ctx.sighash 0xffffffff 0 with
  | none => simp [observe]
  | some msg =>
    simp [observe]
    constructor
    · intro h
      rcases h with ⟨_, _, _, _, _, hread, _, _, _, hsha, hwidth, _, _, _, hhash,
        _, _, hmsg, _, _, _, _, _, _, hlast, hverify, hend, hrem⟩
      have hstream : stream.length = 96 := by omega
      have htake : (stream.drop 32).take 64 = stream.drop 32 :=
        List.take_of_length_le (by simp [hstream])
      have hsig : ctx.schnorr (.named 0) (stream.take 32) (stream.drop 32) msg = true := by
        cases hs : ctx.schnorr (.named 0) (stream.take 32) (stream.drop 32) msg
        · simp [htake, hs, scriptTruthy] at hverify
        · rfl
      simp [hstream, htake, hsig, hwidth, units] at hlast hrem
      exact ⟨hstream, by omega, hsha, hhash, hmsg, hsig⟩
    · rintro ⟨hstream, hbudget, hsha, hhash, hmsg, hsig⟩
      have htake : (stream.drop 32).take 64 = stream.drop 32 :=
        List.take_of_length_le (by simp [hstream])
      simp [hstream, hbudget, hsha, hhash, hlen, hmsg, htake, hsig, units, scriptTruthy]

/-- No choice of the literal key hash can turn this script into an upgrade marker. -/
theorem signed_ne_marker (ctx : Context) (digest stream : Bytes)
    (hlen : digest.length = 20) (budget : Nat) :
    evalLeaf ctx (encodeKeyHashSignature digest) stream budget ≠ some .marker := by
  rw [evalLeaf, Wire.scan_signedCode digest hlen]
  cases h : execCode ctx none (Wire.signedCode digest) { stream, work := budget } with
  | none => simp [h]
  | some st => simp [h, finish]

end RegScript.VM
