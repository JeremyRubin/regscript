import RegScript.HostLeaf
import RegScript.SLHDigest
import RegScript.SLHBinding

namespace RegScript.Host

/-- The actual transaction digest and the observed state after the two H_msg
hashes in the selected SLH leaf. The witness supplies the randomizer and
the committed header, while the host supplies the message. -/
structure SLHMessageTrace (tx : Tx) (idx : UInt32) (k stream siblings : Bytes)
    (payload : Option Bytes) (msg : Bytes) : Prop where
  lookup : sighash Hash.sha256 tx idx (leafHash Hash.sha256 (SLH.program k))
    (payload.map (fun data => 0x50 :: data)) 0xffffffff 0 = some msg
  size : msg.length = 32
  executed : ∃ input mid, tx.inputs[idx.toNat]? = some input ∧
    VM.execCode (leafContext tx input idx (SLH.program k) payload)
      (.start (SLH.program k) (SLH.code k)) (SLH.digestCode k)
      { stream := stream, work := 571 + witnessSize (leafWitness (SLH.program k) stream siblings payload) }
      = some mid ∧
    mid.registers 7 = msg ∧
    mid.registers 1 = Hash.sha256 ((stream.drop 128).take 16 ++ (stream.drop 64).take 64 ++ msg) ∧
    mid.registers 8 = SLH128s.messageDigest (stream.take 16) ((stream.drop 64).take 64)
      ((stream.drop 128).take 16) msg

/-- Every successful positive-depth spend of the 199-byte template feeds
exactly one concrete SIGHASH_DEFAULT message into both stages of H_msg. -/
theorem slhInput_unique_message {tx : Tx} {idx : UInt32} {k stream siblings : Bytes}
    {payload : Option Bytes} (hk : k.length = 32) (positive : siblings ≠ [])
    (accepted : (checkInput tx idx (leafWitness (SLH.program k) stream siblings payload)).isSome) :
    ∃ msg, SLHMessageTrace tx idx k stream siblings payload msg ∧
      ∀ other, SLHMessageTrace tx idx k stream siblings payload other → other = msg := by
  obtain ⟨input, hi, ran⟩ := eval_of_checkInput positive accepted
  obtain ⟨msg, mid, lookup, size, steps, r7, r1, r8⟩ :=
    SLH.accepted_messageDigest (leafContext tx input idx (SLH.program k) payload) k stream hk _ ran
  have trace : SLHMessageTrace tx idx k stream siblings payload msg :=
    ⟨lookup, size, input, mid, hi, steps, r7, r1, r8⟩
  exact ⟨msg, trace, fun _ other => Option.some.inj (other.lookup.symm.trans trace.lookup)⟩

end RegScript.Host
