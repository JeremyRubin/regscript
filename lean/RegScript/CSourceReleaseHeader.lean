import RegScript.CSource.Header.Program
import RegScript.CSourceBankScan
import RegScript.CSource.Header.Results
import RegScript.CSourceScanControl
import RegScript.CSource.Batch.Execution
import RegScript.ReleaseScan

namespace RegScript.CSource.ReleaseHeader
open Wire

open HeaderDispatch (fields)

open RestrictedC.Verifier.Walk (importedIsDequePolicyMarker)

private inductive Route where
  | marker | loop | policy | base

private def dst (h : UInt8) := h.toNat &&& fields.mask

/-- The unsigned family and destination passed to rs_base_op. -/
def baseArgs (h : UInt8) : Nat × Nat :=
  let p := HeaderProgram.selected
  p.base.arguments (h.toNat >>> p.dispatch.shift) (h.toNat &&& p.dispatch.mask)

theorem baseArgs_eq (h : UInt8) : baseArgs h = (h.toNat / 16, h.toNat % 16) := by
  rw [baseArgs, HeaderProgram.selected_eq]
  dsimp only [HeaderProgram.program]
  rw [HeaderOrdinary.base_args]
  exact HeaderDispatch.split_eq h

private def route (h : UInt8) : Route :=
  let op := h.toNat >>> fields.shift
  let rep := cEnumValue! "OP_REPEAT"
  if op == fields.marker1 || op == fields.marker2 ||
      op == fields.marker3 || (op == rep && dst h != 0) ||
      h.toNat == fields.equalMarker then .marker
  else if op == rep then .loop
  else if op == cEnumValue! "OP_POLICY" then .policy
  else .base

/-- Base instructions reach rs_base_op in execution mode. -/
def isBase (h : UInt8) : Bool :=
  match route h with | .base => true | _ => false

/-- Return the decoded destination on the production policy arm. -/
def policyDest? (h : UInt8) : Option Nat :=
  match route h with | .policy => some (dst h) | _ => none

theorem policyDest_eq (h : UInt8) (pol : h.toNat / 16 = 11) :
    policyDest? h = some (h.toNat % 16) := by
  have table : ∀ i : Fin 256, i.val.toUInt8.toNat / 16 = 11 →
      policyDest? i.val.toUInt8 = some (i.val.toUInt8.toNat % 16) := by decide +kernel
  simpa using table ⟨h.toNat,h.toNat_lt⟩ (by simpa using pol)

theorem policyArgs_eq (h k : UInt8) (pol : h.toNat / 16 = 11) :
    (policyDest? h).map (HeaderOrdinary.policy.arguments k.toNat) =
      some (k.toNat,h.toNat % 16) := by
  rw [policyDest_eq h pol, Option.map_some, HeaderOrdinary.policy_args]

private def markerCode : String → Option Nat
  | "DeclRefExpr EnumConstantDecl P_RIPEMD160:int" => some (cEnumValue! "P_RIPEMD160")
  | "DeclRefExpr EnumConstantDecl P_SHA1:int" => some (cEnumValue! "P_SHA1")
  | "DeclRefExpr EnumConstantDecl P_HASH160:int" => some (cEnumValue! "P_HASH160")
  | "DeclRefExpr EnumConstantDecl P_DEPTH:int" => some (cEnumValue! "P_DEPTH")
  | "DeclRefExpr EnumConstantDecl P_FROMALT:int" => some (cEnumValue! "P_FROMALT")
  | _ => none

private def markerKind := (HeaderPredicate.marker markerCode importedIsDequePolicyMarker).get (by rfl)

theorem marker_eq (k : Nat) : markerKind k = ReleaseControl.policyMarker k := by rfl

private def afterPolicy (header k : UInt8) (memory : Bytes) (r : Reader) : Option Wire.Frame := do
  if dst header != 0 && ReleaseFrame.requiresZero k then return .success
  if k.toNat = ReleaseFrame.ifKind then ScanControl.branchFrame memory r
  else HeaderOrdinary.scanPolicy k memory r

private theorem afterPolicy_eq (h k : UInt8) {memory : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live memory sizeMax) (narrow : sizeMax < 2^32)
    (destination : (dst h != 0) = (h != 0xb0)) :
    afterPolicy h k memory r = ReleaseControl.policy h k (r.unread memory) := by
  rw [← ReleaseFrame.native_policy_eq]
  unfold afterPolicy ReleaseFrame.nativePolicy
  rw [destination]
  by_cases reserved : h != 0xb0 && ReleaseFrame.requiresZero k
  · simp [reserved]
  · simp [reserved, ReleaseFrame.shape]
    by_cases isIf : k.toNat = ReleaseFrame.ifKind
    · rw [if_pos isIf, if_pos isIf, ScanControl.branch_eq live narrow]
      have lit : k = 0x14 := UInt8.toNat_inj.mp isIf
      rw [lit]
      rfl
    · rw [if_neg isIf, if_neg isIf, HeaderOrdinary.scanPolicy_eq live narrow,
        PolicyRead.ordinary_policy live]

private inductive Special where
  | policyMarker | batch | call | bank | forbiddenSite | ordinary

private def special (definition : Bool) (k : UInt8) : Special :=
  if markerKind k.toNat then .policyMarker
  else if k.toNat = cEnumValue! "RS_DEQUE_BATCH" then .batch
  else if k.toNat = cEnumValue! "RS_DEQUE_CALL" then .call
  else if fields.firstBank ≤ k.toNat && k.toNat ≤ fields.lastBank then .bank
  else if definition && k.toNat = cEnumValue! "P_SIGSITE" then .forbiddenSite
  else .ordinary

private def specialSpec (definition : Bool) (k : UInt8) : Special :=
  if ReleaseControl.policyMarker k.toNat then .policyMarker
  else if k.toNat = 0x3e then .batch
  else if k.toNat = 0x3f then .call
  else if 0x40 ≤ k.toNat && k.toNat ≤ 0xa6 then .bank
  else if definition && k.toNat = 0x1b then .forbiddenSite
  else .ordinary

private theorem special_eq (definition : Bool) (k : UInt8) :
    special definition k = specialSpec definition k := by
  unfold special
  rw [marker_eq]
  rfl

private def direct (dst : Nat) (definition : Bool) (count : Nat) (mem : Bytes) (r : Reader) :
    Option (Nat × Bytes) := do
  let (id,next) ← HeaderInvoke.read dst definition count (Reader.word? mem) r
  return (id,next.unread mem)

private theorem direct_eq {r : Reader} {mem : Bytes} {max : Nat} (live : r.Live mem max)
    (dst : Nat) (definition : Bool) (count : Nat) :
    direct dst definition count mem r =
      HeaderInvoke.read dst definition count ReleaseBatch.u32 (r.unread mem) := by
  rw [direct,HeaderInvoke.read_eq,HeaderInvoke.read_eq]
  by_cases valid : dst = 0 ∧ !definition
  · simp only [guard,valid,pure,bind,Option.bind_assoc,Option.bind_some]
    apply Reader.u32_bind live
    intro n t _
    by_cases good : n < count <;> simp [good,failure]
  · simp only [guard,if_neg valid]; rfl

private def policyFrame (d : ReleaseDirectory.Directory) (definition : Bool) (loops : Nat)
    (h k : UInt8) (mem : Bytes) (r : Reader) : Option ReleaseControl.Frame := do
  match special definition k with
  | .policyMarker => some (.ordinary .success)
  | .forbiddenSite => none
  | .batch =>
    guard (HeaderBatch.allows (dst h) definition loops)
    let (batch, rest) ← BatchRead.checked d.routines.length d.banks.length (520000-d.bankBytes) mem r
    return .special (.batch batch) rest
  | .call =>
    let (id, rest) ← direct (dst h) definition d.routines.length mem r
    return .special (.call id) rest
  | .bank => BankScan.operands (dst h) k.toNat mem r
  | .ordinary => return .ordinary (← afterPolicy h k mem r)

def operands (d : ReleaseDirectory.Directory) (definition : Bool) (loops : Nat)
    (h : UInt8) (mem : Bytes) (r : Reader) : Option ReleaseControl.Frame :=
  match route h with
  | .marker => some (.ordinary .success)
  | .loop => (ScanControl.repeatFrame mem r).map .ordinary
  | .base => (HeaderOrdinary.scanBase h mem r).map .ordinary
  | .policy => do
    let (k, args) ← Reader.byte? mem r
    policyFrame d definition loops h k mem args

private def family (h : UInt8) : Route → Prop
  | .marker => h.toNat / 16 ∈ [2, 8, 15] ∨ (h.toNat / 16 = 5 ∧ h ≠ 0x50) ∨ h = 0xcf
  | .loop => h = 0x50
  | .policy => h.toNat / 16 = 11 ∧ (dst h != 0) = (h != 0xb0)
  | .base => h ≠ 0xcf ∧
      h.toNat / 16 ∈ [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 14]

private instance (h : UInt8) (r : Route) : Decidable (family h r) := by
  cases r <;> unfold family <;> infer_instance

private theorem families (h : UInt8) : family h (route h) := by
  have table : ∀ i : Fin 256, family i.val.toUInt8 (route i.val.toUInt8) := by
    decide +kernel
  simpa using table ⟨h.toNat, h.toNat_lt⟩

/-- Calls and batches continue from the physical cursor after the policy
byte. Each successful arm returns the unread suffix for the next header. -/
theorem operands_eq (d : ReleaseDirectory.Directory) (definition : Bool) (loops : Nat)
    {r : Reader} {mem : Bytes} {max : Nat} (live : r.Live mem max) (narrow : max < 2^32)
    (h : UInt8) : operands d definition loops h mem r =
      ReleaseControl.frame d definition loops h (r.unread mem) := by
  have spec := families h
  unfold operands
  cases sel : route h <;> rw [sel] at spec
  case marker =>
    obtain hs | ⟨f, ne⟩ | eq := spec
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with f | f | f <;> simp [ReleaseControl.frame, f, Wire.frame]
    · simp [ReleaseControl.frame, f, ne, Wire.frame]
    · subst h; rfl
  case loop =>
    change h = 0x50 at spec
    subst h
    rw [ScanControl.repeat_eq live]
    change (Wire.frame 0x50 (r.unread mem)).map _ = (Wire.frame 0x50 (r.unread mem)).bind _
    cases Wire.frame 0x50 (r.unread mem) <;> rfl
  case base =>
    rw [HeaderOrdinary.scanBase_eq]
    obtain ⟨ordinary, op⟩ := spec
    simp only [List.mem_cons, List.not_mem_nil, or_false] at op
    rcases op with f|f|f|f|f|f|f|f|f|f|f
    all_goals
      first
      | rw [BaseScan.scanBase_frame live .read _ f ordinary]
      | rw [BaseScan.scanBase_frame live .hash _ f ordinary]
      | rw [BaseScan.scanBase_frame live .slice _ f ordinary]
      | rw [BaseScan.scanBase_frame live .joinBits _ f ordinary]
      | rw [BaseScan.scanBase_frame live .join _ f ordinary]
      | rw [BaseScan.scanBase_frame live .path _ f ordinary]
      | rw [BaseScan.scanBase_frame live .digits _ f ordinary]
      | rw [BaseScan.scanBase_frame live .sumAbs _ f ordinary]
      | rw [BaseScan.scanBase_frame live .equal _ f ordinary]
      | rw [BaseScan.scanBase_frame live .sighash _ f ordinary]
      | rw [BaseScan.scanBase_frame live .chain _ f ordinary]
      simp [ReleaseControl.frame, f, bind, Option.bind]
      cases Wire.frame h (r.unread mem) <;> rfl
  case policy =>
    obtain ⟨pol, dest⟩ := spec
    rw [PolicyRead.byte_step live]
    cases bs : r.unread mem with
    | nil => simp [ReleaseControl.frame, pol]
    | cons k tail =>
      have room : 1 ≤ r.len - r.pos := by rw [← Reader.unread_length live, bs]; simp
      have rest : (r.skip 1).unread mem = tail := by rw [Reader.unread_skip, bs]; rfl
      have backed := Reader.skip_live live room
      have dstEq : dst h = h.toNat % 16 := congrArg Prod.snd (HeaderDispatch.split_eq h)
      simp only [List.head?_cons, Option.map_some, bind, Option.bind_some, ReleaseControl.frame,
        pol, bne_self_eq_false, Bool.false_eq_true, if_false, policyFrame, special_eq, specialSpec,
        dstEq, afterPolicy_eq h k backed narrow dest, BatchRead.checked_eq backed, direct_eq backed,
        BankScan.operands_eq backed _ _ (Nat.mod_lt h.toNat (by decide : 0 < 16)), rest]
      by_cases policyMarker : ReleaseControl.policyMarker k.toNat
      · simp [policyMarker]
      · simp only [policyMarker, Bool.false_eq_true, if_false]
        by_cases batch : k.toNat = 0x3e
        · simp [batch, HeaderBatch.allows_eq]
        · simp only [batch, if_false]
          by_cases call : k.toNat = 0x3f
          · simp [call, HeaderInvoke.read_eq, Option.bind_assoc]
          · simp only [call, if_false]
            by_cases bank : 0x40 ≤ k.toNat && k.toNat ≤ 0xa6 <;>
              by_cases site : definition && k.toNat = 0x1b <;> simp [bank, site]

end RegScript.CSource.ReleaseHeader
