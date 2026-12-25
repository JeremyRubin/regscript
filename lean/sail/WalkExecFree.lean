import WalkExecStream
import Link.Host

/-! The external free call takes the owner, including null on the
  resident path. Only the spill area is read after the import.
  Leave the bytes of released storage unconstrained. -/
namespace RegScript.RV64.SailProof.WalkBatch

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace Preflight

open Native.Scan CSource.ReleaseScan

open CSource.Charge

variable {domain : Nat → Prop} {v w t r u caller : Registers} {s : Cpu} {m a z : RAM}
  {text bytes : List Nat} {site fuel pc addr workspace origin slots width size count : Nat}
  {program : List UInt8} {work : Work} {dir : ReleaseControl.Directory}
variable {p n start owner storage : Nat}

variable {ok : Bool}

def CallerResult (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (caller : Registers) (pc : Nat) (m : RAM) (ok : Bool) :=
  ∃ fuel t, Preserved caller t ∧ t 10 = ok.toNat ∧ Link.AtPC text domain s fuel pc t m

def ThroughFree (text : List Nat) (domain : Nat → Prop) (s : Cpu)
    (v caller : Registers) (pc : Nat) (m : RAM) (site owner : Nat) (ok : Bool) :=
  ∃ fuel w, Link.AtPC text domain s fuel 49159 w m ∧ w 10 = owner ∧ w 1 = address (site+266) ∧
    ∀ back t a, Ready back t (ptr (site+266)) → Covers back a domain → Restores w t →
      (∀ k, v 2+20544 ≤ k → k < v 2+22576 → a k = m k) →
      CallerResult text domain back caller pc a ok

theorem ThroughFree.realize (run : ThroughFree text domain s v caller pc m site owner ok)
    (kept : ∀ k, v 2+20544 ≤ k → k < v 2+22576 → a k = m k) :
    ∃ back, CallerResult text domain back caller pc a ok := by
  obtain ⟨_, _, hit, _, link, resume⟩ := run
  obtain ⟨_, _, ready, ram, saved, _⟩ := hit.hostReturn a (p := 0) (by decide)
  rw [link] at ready
  exact ⟨_, resume _ _ _ ready ram saved kept⟩

private theorem freeValues (op : Alu) (w : Registers) (pc : Nat) :
    let t := put (put w 10 (op.plus (w 9) 0)) 1 (address pc)
    Restores w t ∧ t 10 = op.plus (w 9) 0 ∧ t 1 = address pc := by
  refine ⟨?_, rfl, rfl⟩
  intro k ne quiet
  have free : k ≠ 10 := by simp [volatile] at quiet; omega
  simp only [put, ne, free, ↓reduceIte]

theorem Cleanup.free (out : Cleanup text domain s v caller pc m site owner ok)
    (code : ExecExit (loadLinked text 0) site) (exit : DequeExit (loadLinked text 0) site)
    (image : Link.Image text) :
    ThroughFree text domain s v caller pc m site owner ok := by
  obtain ⟨fuel,w,hit,frame,ptr,fits,result⟩ := out
  obtain ⟨call, value, link⟩ := freeValues rv w (site+266)
  have copy : rv.plus (w 9) 0 = owner := by rw [ptr]; exact Nat.mod_eq_of_lt fits
  refine ⟨fuel+3, _, ?_, value.trans copy, link, ?_⟩
  · apply hit.then_tail image (by decide)
    rw [code.owner, Replay.direct_call code.free]
  intro back t a ready ram saved kept
  have same := composeSaved call saved
  have bit : rv.plus (t 8) 0 = ok.toNat := by
    rw [same 8 (by decide) rfl, result]
    cases ok <;> rfl
  have step : Link.AtPC text domain back 2 (site+136) (put t 10 ok.toNat) a := by
    apply image.segment (by decide) ready ram
    rw [code.result, bit]
    exact Link.Reaches.tail _ _ _ _
  have steady := (Steady.ofRestores same).write 10 ok.toNat (by decide)
  obtain ⟨_, abi, answer, last⟩ :=
    exit.finish image step ((frame.steady steady).keepSpills kept)
  exact ⟨_, _, abi, answer, last⟩

end Preflight

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch
