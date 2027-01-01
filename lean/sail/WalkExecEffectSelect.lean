import WalkExecEffectGuard

/-! In execution mode the mask table sends assigned effects to
  rs_policy_op. Read the kind from the same linked constants used
  for the scan. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {s : Cpu} {m : RAM}
  {text bytes : List Nat} {site pc addr start owner count first len : Nat}
  {program : List UInt8} {work : Work} {calls : UInt32} {b : UInt8}
  {cur : Suspended} {fs : List Suspended} {l : Site} {live peak : RoutineDepth.Frames}
variable {w t r u : Registers} {a : RAM} {kind : UInt8} {bs : List UInt8}
  {policy take fuel : Nat}

open Effect

structure EffectCode (text bytes : List Nat) (addr start policy : Nat) : Prop where
  mask : Effect.Code (loadLinked text 0) start
  table : ∀ {domain m}, Link.Rodata domain addr bytes m → Effect.Table domain m
  exit : ScanExit text start
  setup : ∀ op t, runSegment (loadLinked text 0) op 6 (start+420) t =
    let u := put (put t 10 (op.plus (t 19) 0)) 11 (op.plus (t 12) 0)
    let u := put (put u 12 (op.plus (t 13) 0)) 13 (op.plus 0 0)
    runSegment (loadLinked text 0) op 2 (start+424) u
  call : Replay.callTarget (loadLinked text 0) (start+424) = some (address policy)
  packedBack : ∀ op t, runSegment (loadLinked text 0) op 1 (start+541) t =
    .tail (address (start+144)) t
  back : ∀ op t, runSegment (loadLinked text 0) op 1 (start+426) t =
    .tail (address (start+144)) t
  literalBack : ∀ op t, runSegment (loadLinked text 0) op 1 (start+371) t =
    .tail (address (start+144)) t

theorem EffectCode.select (code : EffectCode text bytes addr start policy)
    (hit : Link.AtPC text domain s fuel (start+296) t m)
    (saved : WalkCaller domain v w t caller pc m site owner)
    (regs : EffectAt w t b) (rom : Link.Rodata domain addr bytes m)
    (family : b.toNat / 16 = 5) (assigned : ReleaseEffectFields.kind b = some kind) :
    ∃ u, WalkCaller domain v w u caller pc m site owner ∧
      u 19 = w 10 ∧ u 12 = w 12 ∧ u 13 = kind.toNat ∧
      Link.AtPC text domain s (fuel+10) (start+420) u m := by
  obtain ⟨small, header, condition⟩ := fields family
  have check := code.mask.test rv t
  dsimp only at check
  rw [regs.dst, if_neg (mt condition.mp (by rw [assigned]; simp))] at check
  have first := hit.then_tail code.exit.image (by decide) check
  have data : readLE m 1 (0x1b85c + lo b) = kind.toNat := by
    have word := (code.table rom).values ⟨lo b, small⟩
    dsimp only at word
    rw [header, assigned] at word
    exact word
  let r := Effect.tested rv t
  have dst : r 13 = lo b := regs.dst
  have mode : r 8 = 0 := regs.mode
  have addrEq : rv.plus (rv.plus (rv.plus 0x1c000 (2^64-1956)) (r 13)) 0 = 0x1b85c + lo b := by
    rw [dst]
    exact (show ∀ i : Fin 16, rv.plus (rv.plus (rv.plus 0x1c000 (2^64-1956)) i.val) 0 =
      0x1b85c + i.val by decide +kernel) ⟨lo b, small⟩
  have inner (op : Alu) :
      Frame domain w (site+216) (Effect.selected op (Effect.tested op t) kind.toNat) m := by
    unfold Effect.selected Effect.tested
    iterate 8 refine Frame.write ?_ _ _ (by decide)
    exact saved.inner
  refine ⟨_, ⟨saved.args, saved.call, saved.outer, inner rv⟩, regs.machine, regs.reader, rfl, ?_⟩
  apply first.then_segment code.exit.image (k := 5) (by decide)
  rw [code.mask.select, addrEq]
  refine Link.Reaches.load (fun j lo hi => (code.table rom).mapped j (by omega) (by omega)) data ?_
  dsimp only
  rw [if_pos mode]
  exact Link.Reaches.tail _ _ _ _

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
