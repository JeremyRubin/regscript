import WalkExtendedByte

/-! Count how many bytes the scanner must consume after each field.
Keep the same canonical short and long forms as readFields. -/
namespace RegScript.RV64.SailProof.WalkBatch.Extended

open BatchId Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start ext byte take fuel site pos k : Nat}
  {bs rest : List UInt8} {b kind : UInt8}

open Extensions

def framed (bs : List UInt8) (n : Option Nat) := n.bind fun i => Wire.fixed i bs

theorem step {n : Option Nat} (x : UInt8)
    (out : OperandStep text domain s v pc p len m (framed bs n)) :
    OperandStep text domain s v pc p len m (framed (x::bs) (n.map (·+1))) := by
  cases n with
  | none => exact out
  | some k => exact prepend x out

def longBytes : List UInt8 → Option Nat
  | [] => none
  | x::_ => if 6 ≤ x.toNat then some (x.toNat+1) else none

def validState (field : Nat) (flag : UInt8) :=
  if flag < 128 then decide (field = 0) else decide (flag &&& 127 ≠ 32)

def stateBytes (field code : Nat) : List UInt8 → Option Nat
  | [] => none
  | x::xs => if validState field x then
      (if code%8 < 7 then some (code%8-1) else longBytes xs).map (·+1)
    else none

def metadataBytes (field : Nat) : List UInt8 → Option Nat
  | [] => none
  | x::xs =>
    let n := x.toNat
    if n = 0 ∨ (8 ≤ n ∧ n ≤ 192) then some (n%128+1)
    else if n ≤ 199 then (stateBytes field n xs).map (·+1)
    else none

def streamBytes : List UInt8 → Option Nat
  | [] => none
  | x::xs => (if x.toNat ≥ 32 then some (x.toNat / 32) else metadataBytes x.toNat xs).map (·+1)

private theorem size :
    (StreamingSha.readFields bs).map (fun f => f.headerSize+f.count) = streamBytes bs := by
  cases bs with
  | nil => rfl
  | cons x xs =>
    simp only [StreamingSha.readFields, streamBytes, List.getElem?_cons_zero,
      bind, pure, Pure.pure, Option.bind, guard]
    by_cases quick : x.toNat ≥ 32
    · simp [quick, Nat.add_comm]
    simp only [quick, ↓reduceIte]
    cases xs with
    | nil => rfl
    | cons y ys =>
      dsimp only [metadataBytes, List.getElem?_cons_succ, List.getElem?_cons_zero]
      by_cases normal : y.toNat = 0 ∨ 8 ≤ y.toNat ∧ y.toNat ≤ 192
      · simp [normal]; omega
      simp only [normal, ↓reduceIte]
      by_cases valid : y.toNat ≤ 199
      · simp only [valid, ↓reduceIte]
        cases ys with
        | nil => rfl
        | cons z zs =>
          dsimp only [stateBytes, validState, List.getElem?_cons_succ, List.getElem?_cons_zero]
          by_cases ok : (if z < 128 then x.toNat = 0 else z &&& 127 ≠ 32)
          · have good : (if z < 128 then decide (x.toNat = 0) else decide (z &&& 127 ≠ 32)) =
                true := by by_cases sign : z < 128 <;> simp [sign] at ok ⊢ <;> assumption
            simp only [ok, good, ↓reduceIte]
            by_cases small : y.toNat%8 < 7
            · simp [small]; omega
            simp only [small, ↓reduceIte]
            cases zs with
            | nil => rfl
            | cons w ws =>
              by_cases big : 6 ≤ w.toNat <;> simp [longBytes, big] <;> first | rfl | omega
          have bad : (if z < 128 then decide (x.toNat = 0) else decide (z &&& 127 ≠ 32)) =
              false := by by_cases sign : z < 128 <;> simp [sign] at ok ⊢ <;> assumption
          simp only [ok, bad, ↓reduceIte]
          rfl
      simp [valid]
      rfl

theorem stream_eq (k : Nat) : Opcode.stream.frame k bs = framed bs (streamBytes bs) := by
  rw [← size, framed, Opcode.frame]
  cases StreamingSha.readFields bs <;> rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Extended
