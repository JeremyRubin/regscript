import RegScript.SLHTransaction
import RegScript.SLHAuthorization

namespace RegScript.Host
open SLH128s

/-- Both messages are the real transaction digests observed in the two
spends. The signature, public seed and header are shared by the streams.
The tree comparison binds the messages up to the concrete events in these
two replays, even for a noncanonical key commitment. -/
theorem slhStream_binding
    {a b : Tx} {i j : UInt32} {k w sa sb : Bytes} {pa pb : Option Bytes}
    (keySize : k.length = 32) (pathA : sa ≠ []) (pathB : sb ≠ [])
    (acceptedA : (checkInput a i (leafWitness (SLH.program k) w sa pa)).isSome)
    (acceptedB : (checkInput b j (leafWitness (SLH.program k) w sb pb)).isSome) :
    ∃ x y, SLHMessageTrace a i k w sa pa x ∧ SLHMessageTrace b j k w sb pb y ∧
      (x = y ∨ DigestBindingEvent (w.take 64) ((w.drop 64).take 64) (w.drop 128) x y) := by
  obtain ⟨x, obsA, _⟩ := slhInput_unique_message keySize pathA acceptedA
  obtain ⟨y, obsB, _⟩ := slhInput_unique_message keySize pathB acceptedB
  obtain ⟨inputA, _, runA⟩ := eval_of_checkInput pathA acceptedA
  obtain ⟨inputB, _, runB⟩ := eval_of_checkInput pathB acceptedB
  let ctxA := leafContext a inputA i (SLH.program k) pa
  let ctxB := leafContext b inputB j (SLH.program k) pb
  obtain ⟨x', lookupA, _, rootA⟩ := SLH.accepted_computedRoot ctxA k w keySize _ runA
  obtain ⟨y', lookupB, _, rootB⟩ := SLH.accepted_computedRoot ctxB k w keySize _ runB
  have ea : x' = x := Option.some.inj (lookupA.symm.trans obsA.lookup)
  have eb : y' = y := Option.some.inj (lookupB.symm.trans obsB.lookup)
  subst x'
  subst y'
  have hw := SLH.accepted_stream_length ctxA k w keySize _ runA
  exact ⟨x, y, obsA, obsB, computedRoot_message_binding _ _ _ _ _ (by simp [hw])
    (rootA.trans rootB.symm)⟩

/-- Two witnesses can supply different openings but the same 7,856-byte
signature. Successful reuse for the same public key either verifies on the
same SIGHASH or exhibits a concrete opening or message-binding event. -/
theorem slhSignature_binding
    {a b : Tx} {i j : UInt32} {pk wa wb sa sb : Bytes} {pa pb : Option Bytes}
    (keySize : pk.length = 32) (sameSig : wa.drop 128 = wb.drop 128)
    (pathA : sa ≠ []) (pathB : sb ≠ [])
    (acceptedA : (checkInput a i (leafWitness (SLH.program (commitment pk)) wa sa pa)).isSome)
    (acceptedB : (checkInput b j (leafWitness (SLH.program (commitment pk)) wb sb pb)).isSome) :
    ∃ x y, SLHMessageTrace a i (commitment pk) wa sa pa x ∧
      SLHMessageTrace b j (commitment pk) wb sb pb y ∧
      (x = y ∨ SLH.OpeningCollision pk wa ∨ SLH.OpeningCollision pk wb ∨
        DigestBindingEvent (seedPad pk) (pureHeader bitcoinContext pk) (wa.drop 128) x y) := by
  have hk : (commitment pk).length = 32 := by simp [commitment]
  obtain ⟨x, obsA, _⟩ := slhInput_unique_message hk pathA acceptedA
  obtain ⟨y, obsB, _⟩ := slhInput_unique_message hk pathB acceptedB
  refine ⟨x, y, obsA, obsB, ?_⟩
  obtain ⟨inputA, _, runA⟩ := eval_of_checkInput pathA acceptedA
  obtain ⟨inputB, _, runB⟩ := eval_of_checkInput pathB acceptedB
  let prog := SLH.program (commitment pk)
  let ctxA := leafContext a inputA i prog pa
  let ctxB := leafContext b inputB j prog pb
  rcases SLH.accepted_verifies ctxA pk wa keySize _ runA with ca | ⟨u, ha, va⟩
  · exact .inr (.inl ca)
  rcases SLH.accepted_verifies ctxB pk wb keySize _ runB with cb | ⟨v, hb, vb⟩
  · exact .inr (.inr (.inl cb))
  have ea : u = x := Option.some.inj (ha.symm.trans obsA.lookup)
  have eb : v = y := Option.some.inj (hb.symm.trans obsB.lookup)
  subst u
  subst v
  rw [← sameSig] at vb
  exact (verify_digest_binding _ _ _ _ va vb).imp_right (fun event => .inr (.inr event))

end RegScript.Host
