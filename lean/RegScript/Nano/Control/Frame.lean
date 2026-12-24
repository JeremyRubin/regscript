import RegScript.CPolicyFrame
import RegScript.Nano.Program.ScheduleGrammar
import RegScript.Nano.Encoding.Wire
import RegScript.Nano.Encoding.Uleb
import RegScript.Nano.Control.CallFrame
import RegScript.Nano.Bank.Frame
import RegScript.Nano.Address
import RegScript.ReleaseControl

/-! Dispatch at a declared-leaf instruction boundary. Input bits 0..7
hold the header and 8..15 the policy byte. Bits 16..21 select a framing
action. Operand bytes, including nested BATCH payloads, go to that
action's reader only after dispatch. -/
namespace RegScript.NanoBase.Scanner
open ReleaseControl

inductive Route where
  | ordinary | marker | batch | call | bank | policy
  deriving DecidableEq, Repr

private def kindRoute (k : Nat) : Route :=
  if ReleaseControl.policyMarker k then .marker
  else if 64 ≤ k && k ≤ 166 then .bank
  else .policy

private def flag : Route → Fin 22
  | .ordinary => 16 | .marker => 17 | .batch => 18
  | .call => 19 | .bank => 20 | .policy => 21

private def emit (r : Route) : Body 22 := .literal (flag r) true
private def kindReg (i : Fin 8) : Fin 22 := ⟨8+i, by omega⟩

private def policyBody : Body 22 :=
  select (byteBits kindReg) 0 (fun k => emit (kindRoute k))

private def headerReg (i : Fin 8) : Fin 22 := ⟨i.val,by omega⟩

def dispatch : Body 22 :=
  select (byteBits headerReg) 0 fun h =>
    if h = 0x5c ∨ h = 0x5e then emit .call
    else if h = 0x5d then emit .batch
    else if h/16 = 11 then policyBody
    else emit .ordinary

private def inputs (h k : UInt8) : Frame 22 := fun i =>
  if i.val < 8 then h.toBitVec.getLsbD i else
  if i.val < 16 then k.toBitVec.getLsbD (i.val-8) else false

private def output (s : Frame 22) : Route :=
  if s 16 then .ordinary else if s 17 then .marker else if s 18 then .batch
  else if s 19 then .call else if s 20 then .bank else .policy

def route (h k : UInt8) : Route :=
  ((run dispatch (inputs h k)).map output).getD .marker

private theorem finish (h k : UInt8) (r : Route) :
    ((run (emit r) (inputs h k)).map output).getD .marker = r := by
  cases r <;> rfl

private theorem policy_eq (h k : UInt8) :
    run policyBody (inputs h k) = run (emit (kindRoute k.toNat)) (inputs h k) := by
  apply select_byte kindReg _ k
  intro i
  simp [kindReg, inputs, show ¬8+i.val < 8 by omega, show 8+i.val < 16 by omega]

theorem route_eq (h k : UInt8) :
    route h k = if h = 0x5c ∨ h = 0x5e then .call else if h = 0x5d then .batch
      else if h.toNat/16 = 11 then kindRoute k.toNat else .ordinary := by
  have encoded : ∀ i, inputs h k (headerReg i) = h.toBitVec.getLsbD i := by
    intro i
    simp [inputs,headerReg,i.isLt]
  unfold route dispatch
  rw [select_byte _ _ _ encoded]
  have call : h.toNat = 0x5c ↔ h = 0x5c := by rw [← UInt8.toNat_inj]; rfl
  have batch : h.toNat = 0x5d ↔ h = 0x5d := by rw [← UInt8.toNat_inj]; rfl
  have restore : h.toNat = 0x5e ↔ h = 0x5e := by rw [← UInt8.toNat_inj]; rfl
  simp only [call,batch,restore]
  split
  · exact finish _ _ _
  split
  · exact finish _ _ _
  split
  · rw [policy_eq,finish]
  · exact finish _ _ _

private def conditional (args : Bytes) : Option Wire.Frame := do
  let cond :: sizes := args | none
  let (t, sizes) ← Compact.read sizes
  let (f, bodies) ← Compact.read sizes
  let (yes, rest) ← Framing.span t bodies
  let (no, rest) ← Framing.span f rest
  return .branch cond (2 + Wire.compactWidth t + Wire.compactWidth f) yes no rest

private theorem conditional_eq (args : Bytes) : conditional args = ReleaseControl.branch args := by
  simp only [conditional,ReleaseControl.branch,Compact.read_eq,Framing.span_eq]
  rfl

def frame (d : Directory) (definition : Option Nat) (_loops : Nat) (h : UInt8)
    (tail : Bytes) : Option ReleaseControl.Frame := do
  if byteEq h 0x53 then return .ordinary (← conditional tail)
  if h.toNat / 16 = 1 then return .ordinary (← ReleaseHashFields.frame tail)
  if h.toNat / 16 = 2 then return .ordinary (← ReleaseConstantFields.frame tail)
  if h.toNat / 16 = 9 then return .ordinary (← Wire.fixed 3 tail)
  if h.toNat / 16 = 10 then return .ordinary (← ReleaseReductionFields.frame tail)
  if h.toNat / 16 = 12 then return .ordinary (← ReleaseEqualFields.frame h tail)
  if h.toNat / 16 = 3 then return .ordinary (← ReleaseSliceFields.frame .short [] tail)
  let k := tail.headD 0
  match route h k with
  | .ordinary =>
    if h.toNat / 16 = 5 ∧ h ≠ 0x50 then return .ordinary (← ReleaseEffectFields.control h tail)
    return .ordinary (← Framing.ordinary h tail)
  | .call => CallFrame.read d definition (h == 0x5e) tail
  | .batch =>
    match ← ScheduleGrammar.read (arities d) d.cursorBanks (callMarker d definition) tail with
    | .marker => return .ordinary .success
    | .parsed b rest => return .special (.batch b) rest
  | next =>
    let _ :: rest := tail | none
    match next with
    | .marker => some (.ordinary .success)
    | .bank => BankFrame.read d.cursorBanks h k rest
    | .policy => return .ordinary (← Framing.policy h k rest)
    | _ => none

theorem frame_eq : frame = ReleaseControl.frame := by
  funext d definition loops h tail
  by_cases cond : h = 0x53
  · subst h; simp [frame,ReleaseControl.frame,byteEq_eq,conditional_eq]
  by_cases call : h = 0x5c ∨ h = 0x5e
  · rcases call with rfl | rfl <;>
      simp [frame,byteEq_eq,route_eq,CallFrame.read_eq,ReleaseControl.frame]
  by_cases batch : h = 0x5d
  · subst h
    simp [frame,byteEq_eq,route_eq,ReleaseControl.frame,ReleaseControl.batchFrame,ScheduleGrammar.read_eq]
    congr 1
  simp only [not_or] at call
  by_cases fam : h.toNat / 16 = 11
  · cases tail with
    | nil => simp [frame,byteEq_eq,cond,route_eq,call,batch,fam,kindRoute,ReleaseControl.frame,policyMarker]
    | cons k rest =>
      by_cases marker : ReleaseControl.policyMarker k.toNat = true <;>
        by_cases bank : 64 ≤ k.toNat ∧ k.toNat ≤ 166 <;>
        simp [frame,byteEq_eq,cond,route_eq,call,batch,fam,kindRoute,ReleaseControl.frame,marker,bank,
          Framing.policy_eq,BankFrame.read_eq]
  · by_cases hash : h.toNat / 16 = 1 <;> by_cases constant : h.toNat / 16 = 2 <;> by_cases slice : h.toNat / 16 = 3 <;>
      simp [frame,byteEq_eq,cond,route_eq,call,batch,ReleaseControl.frame,fam,hash,constant,slice,Framing.ordinary_eq _ _ fam]

def scan (d : Directory) (definition : Option Nat) (wire : Bytes) : Parsed :=
  scanRange d definition wire.length 0 ⟨0,0⟩ wire [] frame

theorem scan_eq : scan = fun d mode wire => ReleaseControl.scan d mode wire := by
  funext d mode wire
  simp [scan, ReleaseControl.scan, frame_eq]

end RegScript.NanoBase.Scanner
