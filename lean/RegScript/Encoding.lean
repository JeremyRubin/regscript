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

end RegScript
