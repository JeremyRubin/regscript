import RegScript.Hashlock
import RegScript.MiniscriptSafety
open RegScript

example (ctx : VM.Context) (h : Vector UInt8 4) (funds : Bytes → Nat) :
    Proof.Implements {ctx with sha256 := Hash.sha256}
      (VM.hashlock 32 4 h.toArray.toList) funds
      (fun w => w.length = 32 ∧ 8 ≤ funds w ∧
        (Hash.sha256 w).take 4 = h.toArray.toList) := by
  simpa [VM.blocks] using VM.hashlock32_implements ctx 32 h funds

example (ctx : VM.Context) (w : Vector UInt8 32) :
    ¬ Proof.RequiresSignature .schnorr {ctx with sha256 := Hash.sha256}
      (VM.hashlock 32 4 ((Hash.sha256 w.toArray.toList).take 4)) (fun _ => 8) := by
  intro required
  let stream := w.toArray.toList
  have run := (VM.hashlock_iff
    {ctx with sha256 := Hash.sha256, schnorr := fun _ _ _ _ => false}
    32 4 ((Hash.sha256 stream).take 4) stream (by simp) (by decide) 8 0).mpr
    (by simp [stream, VM.blocks, VM.units])
  rw [required stream (fun _ _ _ _ => false) (by intros; rfl)] at run
  contradiction
