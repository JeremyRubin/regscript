import WalkPreflightInvoke

/-! Follow the actual backward branch in run_deque_program. The bound
  is on grammar transitions. Each transition constructs its own finite
  trace of Sail instructions. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

variable {domain : Nat → Prop} {v w t : Registers} {pc p start d addr : Nat}
  {m a z : RAM} {wire : List UInt8} {st : State} {s : Cpu}
  {dir : ReleaseControl.Directory} {current : Option Nat} {bytes text : List Nat}
variable {site fuel : Nat} {u r : Registers} {result : Wire.PreflightResult}

structure MainLoop (code : List Insn) (site start : Nat) : Prop extends Invoke code site start where
  again : ∀ w, runSegment code rv 1 (site+7) w =
    if w 10 = w 9 then .tail (address site) w else .tail (address (site+8)) w
  check : ∀ op w, runSegment code op 2 (site+8) w =
    let t := put w 11 (op.plus 0 1)
    if w 10 ≠ t 11 then .tail (address (site+26)) t else .tail (address (site+10)) t

def exitPC (site : Nat) : Wire.PreflightResult → Nat
  | .complete => site+10
  | _ => site+26

def Finished (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v r : Registers) (m : RAM) (site : Nat) (result : Wire.PreflightResult) : Prop :=
  ∃ cost t z, Link.AtPC text domain s cost (exitPC site result) t z ∧
    Restores r t ∧ ScanChanges v z m ∧ t 10 = statusCode result

private theorem MainLoop.exit (loop : MainLoop (loadLinked text 0) site start)
    (image : Link.Image text) (again : r 9 = 3)
    (hit : Link.AtPC text domain s fuel (site+7) t z) (saved : Restores r t)
    (changes : ScanChanges v z m) (value : t 10 = statusCode result) :
    Finished text domain s v r m site result := by
  have ne : t 10 ≠ t 9 := by
    rw [value, saved 9 (by decide) rfl, again]
    cases result <;> decide
  have first := loop.again t
  rw [if_neg ne] at first
  have last := hit.then_tail image (by decide) first
  have done : Link.AtPC text domain s (fuel+1+2) (exitPC site result) (put t 11 1) z := by
    apply last.then_tail image (by decide)
    rw [loop.check]
    change (if t 10 ≠ 1 then Trace.tail (address (site+26)) (put t 11 1)
      else .tail (address (site+10)) (put t 11 1)) = _
    rw [value]
    cases result <;> rfl
  exact ⟨_, _, _, done, fun i ne quiet =>
    (Preserved.put_reg t 11 1 rfl i quiet).trans (saved i ne quiet), changes, value⟩

theorem MainLoop.run (loop : MainLoop (loadLinked text 0) site start)
    (scanner : Code text bytes addr start) (caller : CallerRegs v r) (again : r 9 = 3)
    (mem : Memory domain v p addr bytes wire m) (data : Directory domain v m d p dir none)
    (hit : Link.AtPC text domain s fuel site w a) (saved : Restores r w)
    (same : ScanChanges v a m) (state : ScanState v a st) (ok : Valid wire.length st)
    (n : Nat) (run : (grammar Extensions.reader dir none).run wire n st = some result) :
    Finished text domain s v r m site result := by
  induction n generalizing w a st fuel with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨cost, t, z, back, preserve, change, effect⟩ :=
      loop.returned scanner caller mem data hit saved same state ok
    rw [Grammar.run] at run
    cases move : (grammar Extensions.reader dir none).step wire st with
    | inl status =>
      rw [move] at run effect
      cases Option.some.inj run
      exact loop.exit scanner.headers.image again back preserve change effect
    | inr next =>
      rw [move] at run effect
      obtain ⟨more, valid, fields⟩ := effect
      have branch := loop.again t
      rw [if_pos (more.trans ((preserve 9 (by decide) rfl).trans again).symm)] at branch
      exact ih (back.then_tail scanner.headers.image (by decide) branch)
        preserve change fields valid run

theorem MainLoop.scan (loop : MainLoop (loadLinked text 0) site start)
    (scanner : Code text bytes addr start) (caller : CallerRegs v r) (again : r 9 = 3)
    (mem : Memory domain v p addr bytes wire m) (data : Directory domain v m d p dir none)
    (hit : Link.AtPC text domain s fuel site r m) (state : ScanState v m (initial wire)) :
    Finished text domain s v r m site
      (ReleaseRange.status (ReleaseControl.scan dir none wire Extensions.reader).status) := by
  rw [← root_part Extensions.reader]
  exact loop.run scanner caller again mem data hit (Restores.refl _) (fun _ _ _ _ => rfl)
    state (valid_initial wire) _ ((grammar Extensions.reader dir none).classify_part wire)

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
