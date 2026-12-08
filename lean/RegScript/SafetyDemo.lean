import RegScript.Hashlock
open RegScript

example (ctx : VM.Context) (h : Vector UInt8 4) (funds : Bytes → Nat) :
    Proof.Implements {ctx with sha256 := Hash.sha256}
      (VM.hashlock 32 4 h.toArray.toList) funds
      (fun w => w.length = 32 ∧ 8 ≤ funds w ∧
        (Hash.sha256 w).take 4 = h.toArray.toList) := by
  simpa [VM.blocks] using VM.hashlock32_implements ctx 32 h funds
