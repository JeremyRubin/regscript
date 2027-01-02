import ExecReductionReadCode
import WalkExecAllJoinBitsModel
import RegScript.ReleaseReduction

/-! REDUCE accepts either a pivot byte or a second source.
  Only the vector form looks up the second selector. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseReduction

def reductionOutput (r flags : UInt8) (xs ys : Bytes) : Option Bytes := do
  let mode ← ReleaseReduction.decode (flags.toNat / 8 % 16)
  let other := if flags.toNat < 128 then List.replicate xs.length r else ys
  let total ← reduce mode xs other
  (uintOutput total (flags.toNat % 8 + 1)).map List.reverse

def reductionResult (ord : Option Nat) (b l r flags : UInt8) (st : State) :=
  (SourceOp.value st.registers st.banks ord l).bind fun xs =>
    (if flags.toNat < 128 then some [] else SourceOp.value st.registers st.banks ord r).bind
      fun ys => (reductionOutput r flags xs ys).bind (writeValue st b)

structure ReductionEffects (effects : ReleaseControl.Effects State) : Prop where
  run : ∀ (ords : List Nat) (pos : Nat) (b x y : UInt8) (extra : Bytes) (l r flags : UInt8)
      (ok : Bool) (st : State),
    b.toNat/16 = 10 → BaseOp.ReductionEncoding x y extra l r flags ok → st.code = [] →
    effects.ordinary ords pos b (x::y::extra) st =
      if ok then reductionResult ords.head? b l r flags st else none

theorem reductionOutput.small {r flags : UInt8} {xs ys out : Bytes}
    (hit : reductionOutput r flags xs ys = some out) : out.length ≤ 520 := by
  simp only [reductionOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at hit
  obtain ⟨_, _, _, _, store⟩ := hit
  unfold uintOutput at store
  split at store
  · simp only [Option.map_some] at store
    cases store
    simp only [VM.bigEndian, List.length_map, List.length_reverse, List.length_range]
    omega
  contradiction

private def reductionSource (ord : Option Nat) (r flags : UInt8) : ReleaseMachine.Op Bytes :=
  if flags.toNat < 128 then pure [] else ReleaseMachine.source ord r

theorem ReductionEffects.store (ord : Option Nat) (b l r flags : UInt8) (st : State)
    (clean : st.code = []) :
    (do
      let (_, u) ← (do
        let a ← ReleaseMachine.codeByte
        let b' ← ReleaseMachine.codeByte
        let f ← ReleaseMachine.codeByte
        let xs ← ReleaseMachine.source ord a
        let ys ← reductionSource ord b' f
        let out ← liftM (reductionOutput b' f xs ys)
        ReleaseMachine.write (b.toNat % 16) out :
          ReleaseMachine.Op Unit) {st with code := [l,r,flags]}
      guard u.code.isEmpty
      return u) =
      reductionResult ord b l r flags st := by
  have lifted (v : Option Bytes) (s : State) :
      (liftM v : ReleaseMachine.Op Bytes) s = v.map (fun xs => (xs,s)) := by
    cases v <;> rfl
  have right :
      reductionSource ord r flags {st with code := []} =
      (if flags.toNat < 128 then some [] else SourceOp.value st.registers st.banks ord r).map
        (fun ys => (ys, {st with code := []})) := by
    unfold reductionSource
    split
    · rfl
    exact SourceOp.value.release {st with code := []} ord r
  have same : {st with code := []} = st := by rw [← clean]
  simp only [bind, StateT.bind, ReleaseMachine.codeByte, pure, Option.bind_some, reductionResult,
    SourceOp.value.release]
  cases SourceOp.value st.registers st.banks ord l with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.bind_some, right]
    cases (if flags.toNat < 128 then some [] else SourceOp.value st.registers st.banks ord r) with
    | none => rfl
    | some ys =>
      simp only [Option.map_some, Option.bind_some, lifted]
      cases hit : reductionOutput r flags xs ys with
      | none => rfl
      | some out =>
        simp only [Option.map_some, Option.bind_some, same]
        simpa only [same, bind, pure] using writeValue.store st b out (reductionOutput.small hit)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
