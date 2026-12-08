import RegScript.Model

/-!
Exact wire form of one fixed-register RegScript key-hash template. This
parser recognizes only this template; it is not the general program scanner.
-/

namespace RegScript

/-- `READ r0 32; HASH160 r1 r0; VERIFY_EQUAL r1 <digest>`. -/
def encodeKeyHash (digest : Bytes) : Bytes :=
  [0x00, 0x20, 0xb1, 0x0f, 0x00, 0xc1, 0xff, 0x14] ++ digest

def decodeKeyHash : Bytes → Option Bytes
  | 0x00 :: 0x20 :: 0xb1 :: 0x0f :: 0x00 :: 0xc1 ::
      0xff :: 0x14 :: digest =>
      if digest.length == 20 then some digest else none
  | _ => none

theorem decode_encode_keyHash (digest : Bytes) (hlen : digest.length = 20) :
    decodeKeyHash (encodeKeyHash digest) = some digest := by
  simp [decodeKeyHash, encodeKeyHash, hlen]

/-- Every byte string recognized by this exact-template parser has the
corresponding template encoding. -/
theorem decodeKeyHash_sound (wire digest : Bytes)
    (hdecode : decodeKeyHash wire = some digest) :
    wire = encodeKeyHash digest ∧ digest.length = 20 := by
  cases wire with
  | nil => simp [decodeKeyHash] at hdecode
  | cons a rest =>
    cases rest with
    | nil => simp [decodeKeyHash] at hdecode
    | cons b rest =>
      cases rest with
      | nil => simp [decodeKeyHash] at hdecode
      | cons c rest =>
        cases rest with
        | nil => simp [decodeKeyHash] at hdecode
        | cons d rest =>
          cases rest with
          | nil => simp [decodeKeyHash] at hdecode
          | cons e rest =>
            cases rest with
            | nil => simp [decodeKeyHash] at hdecode
            | cons f rest =>
              cases rest with
              | nil => simp [decodeKeyHash] at hdecode
              | cons g rest =>
                cases rest with
                | nil => simp [decodeKeyHash] at hdecode
                | cons h tail =>
                  simp only [decodeKeyHash] at hdecode
                  split at hdecode
                  · rename_i heq
                    simp at hdecode
                    rcases hdecode with ⟨hlen, hdigest⟩
                    constructor
                    · rw [heq, ← hdigest]
                      rfl
                    · simpa [hdigest] using hlen
                  · simp at hdecode

/-- For the recognized wire shape, the modeled program's acceptance implies
the parameterized key-hash condition. This still assumes the general VM
executes the recognized bytes as the modeled instructions. -/
theorem recognizedKeyHash_sound (primitives : Primitives)
    (wire digest : Bytes) (initial : State)
    (hdecode : decodeKeyHash wire = some digest)
    (haccept : Accepts primitives
      (keyHashTemplate (0 : Register) (1 : Register) 32 digest) initial) :
    wire = encodeKeyHash digest ∧
      (primitives.hash160 initial.stream).take 20 = digest := by
  exact ⟨(decodeKeyHash_sound wire digest hdecode).1,
    keyHashTemplate_accepts primitives 0 1 32 digest initial haccept⟩

/-- `LOADCURVE 0; READ r0 32; READ r1 64; HASH160 r2 r0;
VERIFY_EQUAL r2 <digest>; SIGHASH DEFAULT r3;
BIP340SCHNORR r4 r0 r1 r3; VERIFY r4`. -/
def keyHashSignaturePrefix : Bytes :=
  [0xb0, 0x23, 0x00, 0x00, 0x00, 0x20, 0x01, 0x40,
   0xb2, 0x0f, 0x00, 0xc2, 0xff, 0x14]

def keyHashSignatureSuffix : Bytes :=
  [0xd3, 0x00, 0xb4, 0x24, 0x00, 0x01, 0x03, 0xb0, 0x13, 0x04]

def encodeKeyHashSignature (digest : Bytes) : Bytes :=
  keyHashSignaturePrefix ++ digest ++ keyHashSignatureSuffix

def decodeKeyHashSignature (wire : Bytes) : Option Bytes :=
  let digest := (wire.drop keyHashSignaturePrefix.length).take 20
  if digest.length == 20 && wire == encodeKeyHashSignature digest then
    some digest
  else none

theorem decode_encode_keyHashSignature (digest : Bytes)
    (hlen : digest.length = 20) :
    decodeKeyHashSignature (encodeKeyHashSignature digest) = some digest := by
  simp [decodeKeyHashSignature, encodeKeyHashSignature,
    keyHashSignaturePrefix, keyHashSignatureSuffix, hlen]

theorem decodeKeyHashSignature_sound (wire digest : Bytes)
    (hdecode : decodeKeyHashSignature wire = some digest) :
    wire = encodeKeyHashSignature digest ∧ digest.length = 20 := by
  unfold decodeKeyHashSignature at hdecode
  simp at hdecode
  rcases hdecode with ⟨⟨hlen, hwire⟩, hdigest⟩
  constructor
  · simpa [hdigest] using hwire
  · have htake : ((wire.drop keyHashSignaturePrefix.length).take 20).length = 20 := by
      simpa [List.length_take, List.length_drop] using hlen
    simpa [hdigest] using htake

theorem recognizedKeyHashSignature_sound (primitives : Primitives)
    (wire digest key signature message : Bytes)
    (hdecode : decodeKeyHashSignature wire = some digest)
    (hkey : key.length = 32) (hsig : signature.length = 64)
    (final : State)
    (hrun : runProgram primitives (keyHashSignatureTemplate digest)
      { stream := key ++ signature, transactionDigest := message } = some final) :
    wire = encodeKeyHashSignature digest ∧
      (primitives.hash160 key).take 20 = digest ∧
      primitives.schnorrVerify .secp256k1 key signature message = true := by
  exact ⟨(decodeKeyHashSignature_sound wire digest hdecode).1,
    keyHashSignatureTemplate_sound primitives digest key signature message
      hkey hsig final hrun⟩

/-- Complete byte-level entry point for the one signed template shape. -/
def runKeyHashSignatureWire (primitives : Primitives) (wire : Bytes)
    (key signature message : Bytes) : Option State := do
  let digest ← decodeKeyHashSignature wire
  runProgram primitives (keyHashSignatureTemplate digest)
    { stream := key ++ signature, transactionDigest := message }

theorem runKeyHashSignatureWire_sound (primitives : Primitives)
    (wire key signature message : Bytes)
    (hkey : key.length = 32) (hsig : signature.length = 64)
    (final : State)
    (hrun : runKeyHashSignatureWire primitives wire key signature message =
      some final) :
    ∃ digest : Bytes, wire = encodeKeyHashSignature digest ∧
      digest.length = 20 ∧
      (primitives.hash160 key).take 20 = digest ∧
      primitives.schnorrVerify .secp256k1 key signature message = true := by
  unfold runKeyHashSignatureWire at hrun
  cases hdecode : decodeKeyHashSignature wire with
  | none => simp [hdecode] at hrun
  | some digest =>
      have hrun' : runProgram primitives (keyHashSignatureTemplate digest)
          { stream := key ++ signature, transactionDigest := message } =
          some final := by simpa [hdecode] using hrun
      have hshape := decodeKeyHashSignature_sound wire digest hdecode
      have hauth := keyHashSignatureTemplate_sound primitives digest key
        signature message hkey hsig final hrun'
      exact ⟨digest, hshape.1, hshape.2, hauth.1, hauth.2⟩

theorem runKeyHashSignatureWire_complete (primitives : Primitives)
    (digest key signature message : Bytes)
    (hdigest : digest.length = 20)
    (hkey : key.length = 32) (hsig : signature.length = 64)
    (hhash : (primitives.hash160 key).take 20 = digest)
    (hschnorr : primitives.schnorrVerify .secp256k1 key signature message = true) :
    ∃ final, runKeyHashSignatureWire primitives
      (encodeKeyHashSignature digest) key signature message = some final ∧
      final.stream = [] ∧ final.resultStack = [] ∧ final.altStack = [] := by
  obtain ⟨final, hrun, hstream, hresult, halt⟩ :=
    keyHashSignatureTemplate_complete primitives digest key signature
      message hkey hsig hhash hschnorr
  refine ⟨final, ?_, hstream, hresult, halt⟩
  simp [runKeyHashSignatureWire,
    decode_encode_keyHashSignature digest hdigest, hrun]

/-- The modeled template takes one 96-byte witness stream. -/
def runKeyHashSignatureWitness (primitives : Primitives) (wire stream message : Bytes) :
    Option State :=
  if stream.length == 96 then
    runKeyHashSignatureWire primitives wire (stream.take 32)
      (stream.drop 32) message
  else none

theorem runKeyHashSignatureWitness_sound (primitives : Primitives)
    (wire stream message : Bytes) (final : State)
    (hrun : runKeyHashSignatureWitness primitives wire stream message =
      some final) :
    ∃ digest : Bytes, wire = encodeKeyHashSignature digest ∧
      digest.length = 20 ∧ stream.length = 96 ∧
      (primitives.hash160 (stream.take 32)).take 20 = digest ∧
      primitives.schnorrVerify .secp256k1
        (stream.take 32) (stream.drop 32) message = true := by
  unfold runKeyHashSignatureWitness at hrun
  by_cases hlength : stream.length = 96
  · simp [hlength] at hrun
    have hkey : (stream.take 32).length = 32 := by
      simp [List.length_take, hlength]
    have hsig : (stream.drop 32).length = 64 := by
      simp [List.length_drop, hlength]
    obtain ⟨digest, hwire, hdigest, hhash, hschnorr⟩ :=
      runKeyHashSignatureWire_sound primitives wire (stream.take 32)
        (stream.drop 32) message hkey hsig final hrun
    exact ⟨digest, hwire, hdigest, hlength, hhash, hschnorr⟩
  · simp [hlength] at hrun

theorem runKeyHashSignatureWitness_complete (primitives : Primitives)
    (digest key signature message : Bytes)
    (hdigest : digest.length = 20)
    (hkey : key.length = 32) (hsig : signature.length = 64)
    (hhash : (primitives.hash160 key).take 20 = digest)
    (hschnorr : primitives.schnorrVerify .secp256k1 key signature message = true) :
    ∃ final, runKeyHashSignatureWitness primitives
      (encodeKeyHashSignature digest) (key ++ signature) message = some final ∧
      final.stream = [] ∧ final.resultStack = [] ∧ final.altStack = [] := by
  have hlength : (key ++ signature).length = 96 := by simp [hkey, hsig]
  have htake : (key ++ signature).take 32 = key := by
    simp [hkey]
  have hdrop : (key ++ signature).drop 32 = signature := by
    simp [hkey]
  obtain ⟨final, hrun, hstream, hresult, halt⟩ :=
    runKeyHashSignatureWire_complete primitives digest key signature message
      hdigest hkey hsig hhash hschnorr
  refine ⟨final, ?_, hstream, hresult, halt⟩
  simpa [runKeyHashSignatureWitness, hlength, htake, hdrop] using hrun

end RegScript
