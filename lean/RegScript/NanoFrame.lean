import RegScript.CPolicyFrame
import RegScript.NanoBatchWire
import RegScript.NanoUleb
import RegScript.NanoCallFrame
import RegScript.NanoAddress
import RegScript.ReleaseControl

/-! Dispatch at a declared-leaf instruction boundary. Input bits 0..7
hold the header and 8..15 the policy byte. Bits 16..21 select a framing
action. Operand bytes, including nested BATCH payloads, go to that
action's reader only after dispatch. -/
namespace RegScript.NanoBase.Scanner
open ReleaseControl

inductive Route where
  | ordinary | invalid | batch | call | bank | policy
  deriving DecidableEq, Repr

private def kindRoute (k : Nat) : Route :=
  if k = 12 || k = 13 || k = 15 then .invalid
  else if k = 62 then .batch
  else if k = 63 then .call
  else if 64 ≤ k && k ≤ 165 then .bank
  else .policy

private def flag : Route → Fin 22
  | .ordinary => 16 | .invalid => 17 | .batch => 18
  | .call => 19 | .bank => 20 | .policy => 21

private def emit (r : Route) : Body 22 := .literal (flag r) true
private def kindReg (i : Fin 8) : Fin 22 := ⟨8+i, by omega⟩

private def policyBody : Body 22 :=
  select (byteBits kindReg) 0 (fun k => emit (kindRoute k))

/-- Family B is the bit pattern 1011 in header bits 7..4. An ordinary
header can finish dispatch without a second byte. -/
def dispatch : Body 22 :=
  let ordinary := emit .ordinary
  .branch 7 (.branch 6 ordinary (.branch 5 (.branch 4 policyBody ordinary) ordinary)) ordinary

private def inputs (h k : UInt8) : Frame 22 := fun i =>
  if i.val < 8 then h.toBitVec.getLsbD i else
  if i.val < 16 then k.toBitVec.getLsbD (i.val-8) else false

private def output (s : Frame 22) : Route :=
  if s 16 then .ordinary else if s 17 then .invalid else if s 18 then .batch
  else if s 19 then .call else if s 20 then .bank else .policy

def route (h k : UInt8) : Route :=
  ((run dispatch (inputs h k)).map output).getD .invalid

private theorem finish (h k : UInt8) (r : Route) :
    ((run (emit r) (inputs h k)).map output).getD .invalid = r := by
  cases r <;> rfl

private theorem policy_eq (h k : UInt8) :
    run policyBody (inputs h k) = run (emit (kindRoute k.toNat)) (inputs h k) := by
  apply select_byte kindReg _ k
  intro i
  simp [kindReg, inputs, show ¬8+i.val < 8 by omega, show 8+i.val < 16 by omega]

theorem route_eq (h k : UInt8) :
    route h k = if h.toNat/16 = 11 then kindRoute k.toNat else .ordinary := by
  have nibble : ∀ b : Fin 256, (b.val.toUInt8.toBitVec.getLsbD 7 &&
      !b.val.toUInt8.toBitVec.getLsbD 6 && b.val.toUInt8.toBitVec.getLsbD 5 &&
      b.val.toUInt8.toBitVec.getLsbD 4) = decide (b.val/16 = 11) := by decide +kernel
  have bits := nibble h.toFin
  have same : h.toFin.val.toUInt8 = h := by simp
  rw [same] at bits
  change _ = decide (h.toNat / 16 = 11) at bits
  have decode : run dispatch (inputs h k) =
      run (emit (if h.toNat/16 = 11 then kindRoute k.toNat else .ordinary)) (inputs h k) := by
    unfold dispatch
    simp only [run]
    change (if h.toBitVec.getLsbD 7 then
      (if h.toBitVec.getLsbD 6 then _ else
        (if h.toBitVec.getLsbD 5 then (if h.toBitVec.getLsbD 4 then _ else _) else _))
      else _) = _
    rw [policy_eq]
    have choose : (if h.toNat/16 = 11 then kindRoute k.toNat else Route.ordinary) =
        (if h.toBitVec.getLsbD 7 && !h.toBitVec.getLsbD 6 &&
            h.toBitVec.getLsbD 5 && h.toBitVec.getLsbD 4
         then kindRoute k.toNat else .ordinary) := by rw [bits]; simp
    rw [choose]
    cases h.toBitVec.getLsbD 7 <;> cases h.toBitVec.getLsbD 6 <;>
      cases h.toBitVec.getLsbD 5 <;> cases h.toBitVec.getLsbD 4 <;> rfl
  unfold route
  rw [decode, finish]

private def bank (dst kind : Nat) (rest : Bytes) : Option ReleaseControl.Frame := do
  guard (Arithmetic.lt dst 15)
  let (id, rest) ← if !Arithmetic.lt kind 160 then
    match rest with
    | [] => none
    | i::bs => some (i.toNat, bs)
    else some (kind % 16, rest)
  if kind >>> 4 == 4 || kind == 160 then
    let age :: bs := rest | none
    if byteEq age 255 then
      let (distance, bs) ← Uleb.u32 bs
      return .special (.bank dst kind id (some (age, distance))) bs
    return .special (.bank dst kind id (some (age, 0))) bs
  return .special (.bank dst kind id none) rest

private theorem bank_eq (dst kind : Nat) (rest : Bytes) :
    bank dst kind rest = bankFrame dst kind rest := by
  simp [bank,bankFrame,byteEq_eq,Uleb.u32_eq,Nat.shiftRight_eq_div_pow]
  congr 1

/-- Only a policy-family header consumes a kind byte. In particular a
one-byte SUCCESS marker is complete at the end of the enclosing range. -/
def frame (d : Directory) (definition : Bool) (loops : Nat) (h : UInt8)
    (tail : Bytes) : Option ReleaseControl.Frame := do
  let k := tail.headD 0
  match route h k with
  | .ordinary => return .ordinary (← Framing.ordinary h tail)
  | next =>
    let _ :: rest := tail | none
    let dst := h.toNat % 16
    match next with
    | .ordinary | .invalid => none
    | .batch =>
      guard (dst = 0 ∧ !definition ∧ Arithmetic.lt loops RoutineDepth.repeatLimit)
      let (b, rest) ← BatchWire.read d.routines.length d.banks.length (Arithmetic.sub 520000 d.bankBytes) rest
      return .special (.batch b) rest
    | .call => CallFrame.read d.routines.length definition h rest
    | .bank => bank dst k.toNat rest
    | .policy =>
      guard (!(definition && k.toNat = 0x1b))
      return .ordinary (← Framing.policy h k rest)

theorem frame_eq : frame = ReleaseControl.frame := by
  funext d definition loops h tail
  by_cases fam : h.toNat / 16 = 11
  · have zero : h.toNat%16=0 ↔ h=176 := by rw [← UInt8.toNat_inj]; change _ ↔ h.toNat=176; omega
    cases tail with
    | nil =>
      simp [frame, route_eq, fam, kindRoute, ReleaseControl.frame]
    | cons k rest =>
      by_cases invalid : k.toNat = 12 ∨ k.toNat = 13 ∨ k.toNat = 15
      · simp [frame, route_eq, fam, kindRoute, ReleaseControl.frame, or_assoc, invalid]
      · by_cases batch : k.toNat = 62 <;> by_cases call : k.toNat = 63 <;>
          by_cases bank : 64 ≤ k.toNat ∧ k.toNat ≤ 165 <;>
          cases definition <;> by_cases site : k.toNat = 27 <;>
          simp [frame, route_eq, fam, kindRoute, ReleaseControl.frame, or_assoc,
            invalid, batch, call, bank, site, guard, zero, CallFrame.read_operands, Framing.policy_eq, bank_eq, BatchWire.read_eq]
  · simp [frame, route_eq, ReleaseControl.frame, fam, Framing.ordinary_eq _ _ fam]

def scan (d : Directory) (definition : Bool) (wire : Bytes) : Parsed :=
  scanRange d definition wire.length 0 ⟨0,0⟩ wire [] frame

theorem scan_eq : scan = fun d mode wire => ReleaseControl.scan d mode wire := by
  funext d mode wire
  simp [scan, ReleaseControl.scan, frame_eq]

end RegScript.NanoBase.Scanner
