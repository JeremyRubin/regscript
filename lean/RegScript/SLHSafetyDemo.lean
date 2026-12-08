import RegScript.SLHSpends
open RegScript RegScript.Host RegScript.SLH128s

-- Run the same stream against two authenticated input spends.
example {a b : Tx} {i j : UInt32} {k w pathA pathB : Bytes} {annA annB : Option Bytes}
    (keySize : k.length = 32) (depthA : pathA ≠ []) (depthB : pathB ≠ [])
    (spendA : (checkInput a i (leafWitness (SLH.program k) w pathA annA)).isSome)
    (spendB : (checkInput b j (leafWitness (SLH.program k) w pathB annB)).isSome)
    (binding : ∀ x y, SLHMessageTrace a i k w pathA annA x →
      SLHMessageTrace b j k w pathB annB y →
      ¬ DigestBindingEvent (w.take 64) ((w.drop 64).take 64) (w.drop 128) x y) :
    ∃ msg, SLHMessageTrace a i k w pathA annA msg ∧
      SLHMessageTrace b j k w pathB annB msg := by
  obtain ⟨x, y, traceA, traceB, same | event⟩ :=
    slhStream_binding keySize depthA depthB spendA spendB
  · exact ⟨x, traceA, same ▸ traceB⟩
  · exact False.elim (binding x y traceA traceB event)
