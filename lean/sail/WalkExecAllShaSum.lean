import WalkExecAllShaMeasured

/-! Load the frame metadata and choose the zero or nonzero length path. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

open ReleaseBatch ReleaseControl CSource.Charge
variable {e : Main} {s : Cpu} {t u : Registers}
  {z m : RAM} {fuel ext pc : Nat}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {ptr : Nat}
variable {parts : List Bytes} {raw : Bytes}

private theorem seedFrame (h : ExtensionOp.Frame domain t u pc m) (x y z : Nat) :
    ExtensionOp.Frame domain t (beginSumRegs rv u x y z) pc m := by
  unfold beginSumRegs
  iterate 8 refine ExtensionOp.Frame.put ?_ _ _ (by decide)
  exact h

private theorem seedFields (u : Registers) (n len : Nat) (framed : Bool)
    (bound : n ≤ 64) (size : 40 ≤ len ∧ len ≤ 103) :
    let q := beginSumRegs rv u n framed.toNat len
    q 8 = u 8 ∧ q 9 = u 9 ∧ q 18 = n ∧ q 19 = len ∧
      q 11 = 8*n ∧ q 10 = len-40+(if framed then 8*n else 0) := by
  have sh : rv.left n 3 = 8*n :=
    (show ∀ i : Fin 65, rv.left i.val 3 = 8 * i.val by decide +kernel) ⟨n, by omega⟩
  have seed := streamSeed n len framed bound size
  simp [beginSumRegs, put, sh] at seed ⊢
  exact seed

theorem streamSum (code : Stream.ChargeCode (loadLinked e.text 0) ext)
    (image : Link.Image e.text)
    (hit : Link.AtPC e.text e.domain s fuel (ext+259) u m)
    (live : StreamFrame e.domain t u (e.start+144) m f)
    (span : StreamSpan e t m ptr raw)
    (table : StreamTable e t m parts) :
    ∃ v n, StreamReady e t v m f ptr raw parts ∧
      Link.AtPC e.text e.domain s n (ext+275) v m := by
  let q := beginSumRegs rv u parts.length f.framed.toNat raw.length
  have next := seedFrame live.toFrame parts.length f.framed.toNat raw.length
  obtain ⟨mac, dst, count, size, sh, initial⟩ :=
    seedFields u parts.length raw.length f.framed table.bound span.bounds
  have enter : Link.AtPC e.text e.domain s (fuel+9)
      (if parts.length = 0 then ext+275 else ext+268) q m := by
    apply hit.then_segment image (by decide)
    rw [code.beginSum, live.addr (i := 120) (by decide), live.addr (i := 1239) (by decide),
      live.addr (i := 1224) (by decide)]
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) table.count ?_
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega))
      live.fields.framing ?_
    refine Link.Reaches.load (fun i lo hi => live.stack.mapped i (by omega) (by omega)) span.size ?_
    dsimp only
    split <;> exact Link.Reaches.tail _ _ _ _
  exact streamMeasured (v := q) (raw := raw) (parts := parts) (f := f) code image enter next
    (mac.trans live.machine) (dst.trans live.dst) count size sh initial live span table

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
