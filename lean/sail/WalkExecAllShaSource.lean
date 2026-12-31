import WalkExecAllShaState
import WalkExecAllSegmentInput

/-! Follow the explicit state call and check its returned length.
  The unsigned subtraction rejects both short and oversized states. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl CSource.Charge
variable {s : Cpu} {t u : Registers}
  {m : RAM} {fuel ext pc : Nat}
open ExtensionOp ExtensionOp.Stream Extensions.StreamingSha
variable {f : Fields} {xs : Bytes} {v : Registers}
variable {domain : Nat → Prop} {text : List Nat} {source segments : Nat}

theorem StreamFrame.select (h : StreamFrame domain t u pc m f)
    (code : Stream.SourceCode (loadLinked text 0) ext source segments)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (ext+223) u m) (tag : u 11 = f.state.toNat) :
    ∃ v n, StreamFrame domain t v pc m f ∧ v 1 = address (ext+227) ∧
      v 10 = t 10 ∧ v 11 = f.state.toNat ∧ v 12 = ExtensionOp.base t+1216 ∧
      Link.AtPC text domain s n source v m := by
  let v := put (selectStateRegs rv u) 1 (address (ext+227))
  have call : StreamFrame domain t v pc m f :=
    ((h.temp 12 _ (.inl rfl)).temp 10 _ (.inl rfl)).temp 1 _ (.inr rfl)
  have first := hit.then_tail image (by decide) (code.selectState rv u)
  refine ⟨v, _, call, rfl, ?_, tag, h.addr (by decide),
    first.then_tail image (by decide) (RV64.Replay.direct_call code.sourceCall _)⟩
  change rv.plus (u 8) 0 = _
  rw [h.machine]; exact Nat.mod_eq_of_lt (h.stack.fits 10)

theorem StreamFrame.absent (h : StreamFrame domain t u pc m f)
    (code : Stream.SourceCode (loadLinked text 0) ext source segments)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (ext+227) u m) (ok : u 10 = 0) :
    ∃ v n, StreamFrame domain t v pc m f ∧ v 10 = 0 ∧
      Link.AtPC text domain s n (ext+503) v m := by
  have step := code.found rv u
  dsimp only at step
  rw [ok, if_pos (by rfl)] at step
  exact ⟨_, _, (h.temp 11 _ (.inl rfl)).temp 10 _ (.inl rfl), rfl,
    hit.then_tail image (by decide) step⟩

theorem StreamFrame.loaded (h : StreamFrame domain t u pc m f)
    (code : Stream.SourceCode (loadLinked text 0) ext source segments)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (ext+227) u m) (ok : u 10 = 1)
    (size : readLE m 8 (ExtensionOp.base t+1224) = xs.length) (bound : xs.length ≤ 520) :
    if 40 ≤ xs.length ∧ xs.length ≤ 103 then
      ∃ v n, StreamFrame domain t v pc m f ∧ v 10 = f.count ∧
        Link.AtPC text domain s n (ext+235) v m
    else ∃ v n, StreamFrame domain t v pc m f ∧ v 10 = 0 ∧
      Link.AtPC text domain s n (ext+503) v m := by
  have step := code.found rv u
  dsimp only at step
  rw [ok, if_neg (by decide)] at step
  have first := hit.then_tail image (by decide) step
  let q := foundRegs rv u
  have active : StreamFrame domain t q pc m f :=
    (h.temp 11 _ (.inl rfl)).temp 10 _ (.inl rfl)
  let r := widthCheckRegs rv q xs.length
  have checked : StreamFrame domain t r pc m f :=
    ((active.temp 11 _ (.inl rfl)).temp 11 _ (.inl rfl)).temp 12 _ (.inl rfl)
  have compare : rv.plus 0 63 < rv.plus xs.length (2^64-40) ↔
      ¬ (40 ≤ xs.length ∧ xs.length ≤ 103) := by
    simp only [rv, add]
    omega
  have check : Link.AtPC text domain s (fuel+3+4)
      (if 40 ≤ xs.length ∧ xs.length ≤ 103 then ext+234 else ext+503) r m := by
    apply first.then_segment image (by decide)
    rw [code.widthCheck, active.addr (i := 1224) (by decide)]
    refine Link.Reaches.load (fun i lo hi => h.stack.mapped i (by omega) (by omega)) size ?_
    dsimp only
    simp only [compare, ite_not]
    split <;> exact Link.Reaches.tail _ _ _ _
  split
  · rename_i yes
    rw [if_pos yes] at check
    refine ⟨_, fuel+3+4+1, checked.temp 10 f.count (.inl rfl), rfl, ?_⟩
    apply check.then_segment image (by decide)
    rw [code.reload, checked.addr (i := 1238) (by decide)]
    exact Link.Reaches.load (fun i lo hi => h.stack.mapped i (by omega) (by omega))
      h.fields.entries (.tail _ _ _ _)
  rename_i no
  rw [if_neg no] at check
  exact ⟨r, _, checked, rfl, check⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
