import WalkCallPreflight
import WalkUnaryScan
import WalkEffectScan
import WalkOperands
import WalkPolicyScan
import WalkAluScan
import RegScript.CSource.Physical.ActiveHeader
import RegScript.CSource.ReleaseScanGrammar

/-! All nonempty packed steps except IF and REPEAT have a single
  successor or return immediately. Include the three call headers
  and use the same grammar as the C release scan. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

structure FlatCode (text bytes : List Nat) (addr start : Nat) : Prop where
  headers : Headers text bytes addr start
  calls : ∃ l, Linked text bytes addr start l
  base : ∃ l eqPC slicePC, Operands text bytes addr start l eqPC slicePC
  constant : ∃ compact take, Constant.Reader text start compact take
  effects : ∃ policy byte compact take l,
    Effect.Scanner text bytes addr start policy byte compact take l
  policy : ∃ policy byte compact take sliceSite,
    PackedPolicy.Reader text bytes addr start policy byte compact take sliceSite ∧
    Unary.ScanCode (loadLinked text 0) start byte
  alu : ∃ site byte, Grouped.Reader text start site byte
  loop : ∃ byte, LoopStep text start byte

variable {domain : Nat → Prop} {v w : Registers} {pc p len pos start d addr : Nat}
  {s : Cpu} {m a : RAM} {wire bs : List UInt8} {fs : List Native.Scan.Saved}
  {dir : ReleaseControl.Directory} {current : Option Nat} {b : UInt8}
  {text bytes : List Nat}

theorem FlatCode.preflight (code : FlatCode text bytes addr start)
    (entry : Ready s v (ptr start)) (ram : Covers s m domain)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len m (b::bs))
    (scan : v 11 = 1) (rom : Constants domain v addr bytes m)
    (fields : Bank.Bindings domain v m d dir.cursorBanks)
    (state : ScanState v m ⟨pos, len, fs⟩) (ok : Native.Scan.Valid wire.length ⟨pos, len, fs⟩)
    (wireAt : Native.rangeBytes wire pos len = b::bs)
    (apart : v 12+472 ≤ v 2-4016 ∨ v 2 ≤ v 12)
    (nonnull : p ≠ 0) (notLoop : b ≠ 0x50) (notIf : b ≠ 0x53)
    (calls : isCall b → CallData domain v m start p len d b bs dir current) :
    OperandReply text domain s v pc p m wire ((grammar Extensions.reader dir current).step wire ⟨pos, len, fs⟩) := by
  have active : v 11 ≠ 0 := by omega
  by_cases ext : extended b
  · obtain ⟨_, _, _, _, _, policy, _⟩ := code.policy
    obtain ⟨_, reader⟩ := policy.extension
    refine OperandStep.preflight (grammar Extensions.reader dir current) ?_ state ok wireAt input apart
    exact reader.scan dir current _ code.headers entry ram h input active rom ext
  by_cases control : b.toNat / 16 = 5
  · by_cases call : isCall b
    · obtain ⟨_, reader⟩ := code.calls
      exact reader.preflight entry ram h input scan rom
        fields state ok wireAt apart (grammar Extensions.reader dir current) rfl call (calls call)
    obtain ⟨_, _, _, _, _, effect⟩ := code.effects
    exact effect.preflight code.headers entry ram h input active rom
      ⟨control, notLoop, notIf, ext, call⟩ state ok wireAt apart (grammar Extensions.reader dir current) dir current rfl
  by_cases literal : b.toNat / 16 = 2
  · obtain ⟨_, _, reader⟩ := code.constant
    obtain ⟨_, _, _, _, _, policy, _⟩ := code.policy
    exact reader.preflight code.headers policy.sites entry ram h input active rom
      literal state ok wireAt apart (grammar Extensions.reader dir current) dir current rfl
  by_cases policy : b.toNat / 16 = 11
  · obtain ⟨_, _, _, _, _, reader, _⟩ := code.policy
    exact reader.preflight code.headers entry ram h input active dir fields nonnull rom policy
      state ok wireAt apart (grammar Extensions.reader dir current) current rfl
  by_cases alu : b.toNat / 16 = 8
  · obtain ⟨_, _, reader⟩ := code.alu
    refine OperandStep.preflight (grammar Extensions.reader dir current) ?_ state ok wireAt input apart
    exact reader.scan dir current _ code.headers entry ram h input active rom alu
  by_cases unary : b.toNat / 16 = 13
  · obtain ⟨_, _, _, _, _, policy, route⟩ := code.policy
    obtain ⟨_, reader⟩ := policy.extension
    obtain ⟨_, _, constants⟩ := code.constant
    refine OperandStep.preflight (grammar Extensions.reader dir current) ?_ state ok wireAt input apart
    exact Unary.scan route reader constants dir current _ code.headers entry ram h input scan rom unary
  obtain ⟨_, _, _, reader⟩ := code.base
  exact reader.preflight code.headers entry ram h input active rom
    ⟨literal,control,policy,ext,alu,unary⟩ (fun _ => nonnull) state ok wireAt apart (grammar Extensions.reader dir current)
    dir current rfl

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
