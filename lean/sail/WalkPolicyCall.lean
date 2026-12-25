import WalkOrdinary
import PolicyScan

/-! All three calls to scan_policy pass a reader and a one-byte kind.
  Each call site checks its own result handling. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open CSource.ReleaseFrame

def policyArgs (op : Alu) (w : Registers) (rd arg : Nat) :=
  put (put w 10 (op.plus (w rd) 0)) 11 (op.plus (w arg) 0)

structure PolicyCall (code : List Insn) (site policy rd arg : Nat) : Prop where
  args : ∀ op w, runSegment code op 4 site w =
    runSegment code op 2 (site+2) (policyArgs op w rd arg)
  call : Replay.callTarget code (site+2) = some (address policy)

def PolicyReturn (text : List Nat) (site : Nat) :=
  ∀ ⦃domain s v pc fuel w a⦄, Link.AtPC text domain s fuel (site+4) w a →
    Frame domain v pc w a → Status text domain s v pc a (stepStatus (w 10))

variable {domain : Nat → Prop} {v w u : Registers}
  {pc p len start policy byte compact take site addr fuel : Nat}
  {m a : RAM} {s : Cpu} {text bytes : List Nat} {bs : List UInt8} {kind : UInt8}
variable {rd arg : Nat}

theorem policyReturn_jump (exit_ : ScanExit text start)
    (jump : ∀ w, runSegment (loadLinked text 0) rv 1 (site+4) w =
      .tail (address (start+545)) w) : PolicyReturn text site := by
  intro domain s v pc fuel w a hit frame
  exact exit_.packed (hit.then_tail exit_.image (by decide) (jump w)) frame

private theorem policy_result {status : Nat} {f : Option Wire.Frame}
    (out : Policy.Reply u p len a status f) (rd : u 10 = v 12)
    (away : Outside v a m) (exit_ : Status text domain s v pc a (stepStatus status)) :
    OperandStep text domain s v pc p len m f := by
  refine ⟨a, away, ?_⟩
  cases f with
  | none =>
    change status = 0 at out
    rw [out] at exit_
    exact exit_
  | some f =>
    cases f with
    | success =>
      change status = 2 at out
      rw [out] at exit_
      exact exit_
    | op args rest =>
      obtain ⟨one, suffix⟩ := out
      rw [one] at exit_
      rw [rd] at suffix
      exact ⟨exit_, suffix⟩
    | _ => contradiction

theorem PolicyCall.run (code : PolicyCall (loadLinked text 0) site policy rd arg)
    (scanner : Policy.Scanner text bytes addr policy byte compact take)
    (ret : PolicyReturn text site)
    (hit : Link.AtPC text domain s fuel site w a) (frame : Frame domain v pc w a)
    (h : Caller domain v pc p len) (input : OperandReader (v 12) p len a bs)
    (same : Outside v a m) (rom : Constants domain v addr bytes m)
    (reader : w rd = v 12) (selector : w arg = kind.toNat) :
    OperandStep text domain s v pc p len m
      (Wire.CPolicyFrame.framed (scanPolicyFormat kind).toNat kind bs) := by
  have setup := code.args rv w
  rw [Replay.direct_call code.call] at setup
  have first := hit.then_tail scanner.tail.image (by decide) setup
  have entered := first
  obtain ⟨_, _, ready, _⟩ := entered
  let t := put (policyArgs rv w rd arg) 1 (address (site+4))
  have regs : Restores w t := by
    intro i link quiet
    have ne : i ≠ 10 ∧ i ≠ 11 := by simp [volatile] at quiet; omega
    simp only [t, policyArgs, put, link, ne, ↓reduceIte]
  have sp : t 2 = base v := (regs 2 (by decide) rfl).trans frame.sp
  have data : t 10 = v 12 := by
    change rv.plus (w rd) 0 = v 12
    rw [reader]; exact Nat.mod_eq_of_lt (h.fits 12)
  have op : t 11 = kind.toNat := by
    change rv.plus (w arg) 0 = kind.toNat
    rw [selector]; exact Nat.mod_eq_of_lt (by have := kind.toNat_lt; omega)
  have r := h.baseResources (site := site) sp data rfl (frame.nested_fits h.fits regs ready)
  have := h.top
  have := h.room
  have := r.top
  have := rom.covers
  have := rom.stack
  obtain ⟨_, z, m', abi, kept, out, back⟩ := scanner.run (v := t) first r (data.symm ▸ input)
    op (rom.keep same).toRodata (by omega)
  have live : Frame domain v pc z m' := by
    refine frame.keep (fun i ne q => (abi i q).trans (regs i ne q)) ?_
    intro i lo hi
    have := frame.sp
    have := h.reader
    exact kept i (by omega) (by rw [data]; omega)
  have away : Outside v m' a := fun i stack cursor =>
    kept i (by omega) (by rw [data]; exact cursor)
  exact policy_result out data (away.trans same) (ret back live)

structure PolicySites (text bytes : List Nat) (addr start policy byte compact take : Nat) : Prop where
  scanner : Policy.Scanner text bytes addr policy byte compact take
  exit_ : ScanExit text start
  ordinary : PolicyCall (loadLinked text 0) (start+336) policy 12 13
  test : ∀ op w, runSegment (loadLinked text 0) op 2 (start+340) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 = op.plus 0 1 then .tail (address (start+160)) t else .tail (address (start+342)) t
  other : ∀ w, runSegment (loadLinked text 0) rv 1 (start+342) w =
    .tail (address (start+545)) w
  effect : PolicyCall (loadLinked text 0) (start+402) policy 12 14
  effectReturn : PolicyReturn text (start+402)
  packed : PolicyCall (loadLinked text 0) (start+565) policy 11 13
  packedReturn : PolicyReturn text (start+565)

theorem PolicySites.ordinaryReturn (code : PolicySites text bytes addr start policy byte compact take) :
    PolicyReturn text (start+336) := by
  intro domain s v pc fuel w a hit frame
  have test := code.test rv w
  dsimp only at test
  rw [show rv.plus 0 1 = 1 by rfl] at test
  by_cases one : w 10 = 1
  · rw [if_pos one] at test
    rw [stepStatus, if_pos one]
    exact code.exit_.more (hit.then_tail code.exit_.image (by decide) test)
      (frame.write 11 _ (by decide))
  rw [if_neg one] at test
  have next := hit.then_tail code.exit_.image (by decide) test
  exact code.exit_.packed (w := put w 11 1) (next.then_tail code.exit_.image (by decide) (code.other _))
    (frame.write 11 1 (by decide))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
