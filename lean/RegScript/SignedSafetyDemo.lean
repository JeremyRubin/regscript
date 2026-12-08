import RegScript.MiniscriptSafety
open RegScript RegScript.Proof

example (ctx : VM.Context) (h : Vector UInt8 20) (funds : Bytes → Nat)
    (honest : Bytes → Prop) (availableAfter : Bytes → Bytes → Prop)
    (funded : ∀ w, 91 ≤ funds w)
    (access : KeyHashAvailability ctx h.toArray.toList honest availableAfter) :
    StandardMiniscriptSafety (keyHashContext ctx) (encodeKeyHashSignature h.toArray.toList)
      funds (keyHashPolicy ctx h.toArray.toList) honest availableAfter 96 91 := by
  exact keyHash_standardMiniscriptSafety ctx h funds honest availableAfter funded access
