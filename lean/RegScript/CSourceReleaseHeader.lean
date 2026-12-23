import RegScript.CSource.Value.ReductionFields
import RegScript.CSource.Value.EqualFields
import RegScript.CSource.Header.EffectScan
import RegScript.CSource.Hash.Fields
import RegScript.CSource.Value.SliceFields
import RegScript.CSource.Value.ConstantFields
import RegScript.CSource.Header.Program
import RegScript.CSourceBankScan
import RegScript.CSource.Header.Results
import RegScript.CSource.Header.Predicates
import RegScript.CSourceScanControl
import RegScript.CSource.Batch.Execution
import RegScript.ReleaseScan

namespace RegScript.CSource.ReleaseHeader
open Wire

open HeaderDispatch (fields)

private inductive Route where
  | marker | loop | policy | base

private def dst (h : UInt8) := h.toNat &&& fields.mask

private def route (h : UInt8) : Route :=
  let op := h.toNat >>> fields.shift
  let rep := cEnumValue! "OP_REPEAT"
  if fields.marker ⟨h.toNat,op,dst h,rep⟩ then .marker
  else if fields.isRepeat op then .loop
  else if fields.isPolicy op then .policy
  else .base

private def scanDigits (memory : Bytes) (r : Reader) : Option Wire.Frame :=
  (Reader.take? 3 r).map fun next => .op ((r.unread memory).take 3) (next.unread memory)

private theorem scanDigits_eq {memory : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live memory sizeMax) :
    scanDigits memory r = Wire.fixed 3 (r.unread memory) := by
  simp only [scanDigits,Reader.take?,Reader.take_eq,Wire.CPolicyFrame.fixed_prefix,Reader.unread_length live]
  by_cases room : 3 ≤ r.len - r.pos <;> simp [room,Reader.unread_skip]

private def scanProduct (kind : UInt8) (memory : Bytes) (r : Reader) : Option Wire.Frame :=
  let count := if kind = 12 then 5 else 2
  (Reader.take? count r).map fun next =>
    .op (kind :: (r.unread memory).take count) (next.unread memory)

private theorem scanProduct_eq (kind : UInt8) {memory : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live memory sizeMax) :
    scanProduct kind memory r =
      Wire.fixed (ReleaseProduct.width kind) (kind :: r.unread memory) := by
  simp only [scanProduct,Reader.take?,Reader.take_eq,Wire.CPolicyFrame.fixed_prefix,
    ReleaseProduct.width,Nat.add_comm 1,List.length_cons,List.take_succ_cons,List.drop_succ_cons,
    Nat.add_le_add_iff_right,Reader.unread_length live]
  by_cases room : (if kind = 12 then 5 else 2) ≤ r.len - r.pos <;> simp [room,Reader.unread_skip]

private def afterPolicy (header k : UInt8) (memory : Bytes) (r : Reader) : Option Wire.Frame := do
  if let some form := ReleaseSliceFields.policyForm k then return ← SliceFields.scan form [k] memory r
  if ReleaseProduct.handles k then return ← scanProduct k memory r
  if dst header != 0 && HeaderPredicate.requiresZero k.toNat then return .success
  if k.toNat = ReleaseFrame.ifKind then ScanControl.branchFrame memory r
  else HeaderOrdinary.scanPolicy k memory r

private theorem afterPolicy_eq (h k : UInt8) {memory : Bytes} {r : Reader} {sizeMax : Nat}
    (live : r.Live memory sizeMax) (narrow : sizeMax < 2^32)
    (destination : (dst h != 0) = (h != 0xb0)) :
    afterPolicy h k memory r = ReleaseControl.policy h k (r.unread memory) := by
  rw [← ReleaseFrame.native_policy_eq]
  unfold afterPolicy ReleaseFrame.nativePolicy
  cases form : ReleaseSliceFields.policyForm k
  case some tag => exact SliceFields.scan_eq tag [k] live
  by_cases product : ReleaseProduct.handles k
  · rw [if_pos product,if_pos product]
    exact scanProduct_eq k live
  rw [if_neg product,if_neg product]
  rw [destination,HeaderPredicate.zero_eq]
  by_cases reserved : h != 0xb0 && Wire.CPolicyFrame.requiresZero k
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
  | policyMarker | bank | ordinary

private def special (k : UInt8) : Special :=
  if HeaderPredicate.marker k.toNat then .policyMarker
  else if fields.firstBank ≤ k.toNat && k.toNat ≤ fields.lastBank then .bank
  else .ordinary

private def specialSpec (k : UInt8) : Special :=
  if ReleaseControl.policyMarker k.toNat then .policyMarker
  else if 0x40 ≤ k.toNat && k.toNat ≤ 0xa6 then .bank
  else .ordinary

private theorem special_eq (k : UInt8) :
    special k = specialSpec k := by
  unfold special
  rw [HeaderPredicate.marker_eq]
  rfl

private def direct (d : ReleaseControl.Directory) (definition : Option Nat) (h : UInt8)
    (mem : Bytes) (r : Reader) : Option ReleaseControl.Frame := do
  let (call,next) ← HeaderInvoke.read definition h d.routines.length
    (BatchRead.record (ReleaseControl.arities d) d.cursorBanks.length mem r)
  if ReleaseControl.callMarker d definition call.id then return .ordinary .success
  let mask ← d.returns[call.id]?
  let result := if h == 0x5e then some mask else none
  HeaderCompletion.scan HeaderInvoke.plan.result
    (some (.special (.call ⟨call,d.cursorBanks,result⟩) (next.unread mem)))

private theorem direct_eq (d : ReleaseControl.Directory) (definition : Option Nat) (h : UInt8)
    {r : Reader} {mem : Bytes} {max : Nat} (live : r.Live mem max) :
    direct d definition h mem r =
      ReleaseControl.directFrame d definition (h == 0x5e) (r.unread mem) := by
  simp only [direct,HeaderInvoke.read_eq,ReleaseControl.directFrame,bind,Option.bind_assoc]
  congr 1
  funext _
  apply BatchRead.record_bind live
  intro call next valid
  simp only [pure,Option.bind_some, HeaderCompletion.scan_eq HeaderInvoke.result_eq]

private def batch (d : ReleaseControl.Directory) (definition : Option Nat)
    (mem : Bytes) (r : Reader) : Option ReleaseControl.Frame := do
  match ← BatchRead.checked (ReleaseControl.arities d) d.cursorBanks
      (ReleaseControl.callMarker d definition) mem r with
  | .marker => return .ordinary .success
  | .parsed b rest => return .special (.batch b) rest

private def policyFrame (bindings : Bytes) (h k : UInt8) (mem : Bytes) (r : Reader) : Option ReleaseControl.Frame := do
  match special k with
  | .policyMarker => some (.ordinary .success)
  | .bank => BankScan.operands bindings (dst h) k.toNat mem r
  | .ordinary => return .ordinary (← afterPolicy h k mem r)

def operands (d : ReleaseDirectory.Directory) (definition : Option Nat) (_loops : Nat)
    (h : UInt8) (mem : Bytes) (r : Reader) : Option ReleaseControl.Frame :=
  if HeaderInvoke.plan.direct h then direct d definition h mem r
  else if HeaderBatch.plan.allows h then batch d definition mem r
  else if h = 0x53 then (ScanControl.branchWithPrefix 1 mem r).map .ordinary
  else if h.toNat / 16 = 1 then (HashFields.scan mem r).map .ordinary
  else if h.toNat / 16 = 2 then (ConstantFields.scan mem r).map .ordinary
  else if h.toNat / 16 = 9 then (scanDigits mem r).map .ordinary
  else if h.toNat / 16 = 10 then (ReductionFields.scan mem r).map .ordinary
  else if h.toNat / 16 = 12 then (EqualFields.scan h mem r).map .ordinary
  else if h.toNat / 16 = 3 then (SliceFields.scan .short [] mem r).map .ordinary
  else if h.toNat / 16 = 5 ∧ h ≠ 0x50 then (HeaderEffects.scan h mem r).map .ordinary
  else match route h with
  | .marker => some (.ordinary .success)
  | .loop => (ScanControl.repeatFrame mem r).map .ordinary
  | .base => (HeaderOrdinary.scanBase h mem r).map .ordinary
  | .policy => do
    let (k, args) ← Reader.byte? mem r
    policyFrame d.cursorBanks h k mem args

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
    simp only [route,HeaderDispatch.marker_eq,HeaderDispatch.repeat_eq,HeaderDispatch.policy_eq]
    decide +kernel
  simpa using table ⟨h.toNat, h.toNat_lt⟩

/-- Calls and batches continue from the physical cursor after the header. Each successful arm returns the unread suffix for the next header. -/
theorem operands_eq (d : ReleaseDirectory.Directory) (definition : Option Nat) (loops : Nat)
    {r : Reader} {mem : Bytes} {max : Nat} (live : r.Live mem max) (narrow : max < 2^32)
    (h : UInt8) : operands d definition loops h mem r =
      ReleaseControl.frame d definition loops h (r.unread mem) := by
  have spec := families h
  unfold operands ReleaseControl.frame
  simp only [HeaderInvoke.direct_eq,HeaderBatch.allows_eq]
  by_cases isCall : h = 0x5c ∨ h = 0x5e
  · rw [if_pos isCall,if_pos isCall,direct_eq d definition h live]
  rw [if_neg isCall,if_neg isCall]
  by_cases grouped : h = 0x5d
  · rw [if_pos grouped,if_pos grouped]
    simp only [batch,BatchRead.checked_eq live,ReleaseControl.batchFrame]
    rfl
  rw [if_neg grouped,if_neg grouped]
  by_cases conditional : h = 0x53
  · rw [if_pos conditional,if_pos conditional,ScanControl.branch_prefix_eq 1 live narrow]
    cases ReleaseControl.branch (r.unread mem) 1 <;> rfl
  rw [if_neg conditional,if_neg conditional]
  by_cases hash : h.toNat / 16 = 1
  · rw [if_pos hash,if_pos hash,HashFields.scan_eq live]
    cases ReleaseHashFields.frame (r.unread mem) <;> rfl
  rw [if_neg hash,if_neg hash]
  by_cases constant : h.toNat / 16 = 2
  · rw [if_pos constant,if_pos constant,ConstantFields.scan_eq live]
    cases ReleaseConstantFields.frame (r.unread mem) <;> rfl
  rw [if_neg constant,if_neg constant]
  by_cases digits : h.toNat / 16 = 9
  · rw [if_pos digits,if_pos digits,scanDigits_eq live]
    cases Wire.fixed 3 (r.unread mem) <;> rfl
  rw [if_neg digits,if_neg digits]
  by_cases reduction : h.toNat / 16 = 10
  · rw [if_pos reduction,if_pos reduction,ReductionFields.scan_eq live]
    cases ReleaseReductionFields.frame (r.unread mem) <;> rfl
  rw [if_neg reduction,if_neg reduction]
  by_cases equal : h.toNat / 16 = 12
  · rw [if_pos equal,if_pos equal,EqualFields.scan_eq h live]
    cases ReleaseEqualFields.frame h (r.unread mem) <;> rfl
  rw [if_neg equal,if_neg equal]
  by_cases slice : h.toNat / 16 = 3
  · rw [if_pos slice,if_pos slice,SliceFields.scan_eq _ _ live]
    cases ReleaseSliceFields.frame .short [] (r.unread mem) <;> rfl
  rw [if_neg slice,if_neg slice]
  by_cases effect : h.toNat / 16 = 5 ∧ h ≠ 0x50
  · rw [if_pos effect,if_pos effect,HeaderEffects.scan_eq h live narrow]
    cases ReleaseEffectFields.control h (r.unread mem) <;> rfl
  rw [if_neg effect,if_neg effect]
  cases sel : route h <;> rw [sel] at spec
  case marker =>
    obtain hs | ⟨f, ne⟩ | eq := spec
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with f | f | f <;> simp [f, Wire.frame]
    · simp [f, ne, Wire.frame]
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
    all_goals try exact False.elim (hash f)
    all_goals try exact False.elim (slice f)
    all_goals
      first
      | rw [BaseScan.scanBase_frame live .read _ f ordinary]
      | rw [BaseScan.scanBase_frame live .joinBits _ f ordinary]
      | rw [BaseScan.scanBase_frame live .join _ f ordinary]
      | rw [BaseScan.scanBase_frame live .path _ f ordinary]
      | rw [BaseScan.scanBase_frame live .digits _ f ordinary]
      | rw [BaseScan.scanBase_frame live .sumAbs _ f ordinary]
      | rw [BaseScan.scanBase_frame live .equal _ f ordinary]
      | rw [BaseScan.scanBase_frame live .sighash _ f ordinary]
      | rw [BaseScan.scanBase_frame live .chain _ f ordinary]
      simp [f, bind, Option.bind]
      cases Wire.frame h (r.unread mem) <;> rfl
  case policy =>
    obtain ⟨pol, dest⟩ := spec
    rw [PolicyRead.byte_step live]
    cases bs : r.unread mem with
    | nil => simp [pol]
    | cons k tail =>
      have room : 1 ≤ r.len - r.pos := by rw [← Reader.unread_length live, bs]; simp
      have rest : (r.skip 1).unread mem = tail := by rw [Reader.unread_skip, bs]; rfl
      have backed := Reader.skip_live live room
      have dstEq : dst h = h.toNat % 16 := congrArg Prod.snd (HeaderDispatch.split_eq h)
      simp only [List.head?_cons, Option.map_some, bind, Option.bind_some,
        pol, bne_self_eq_false, Bool.false_eq_true, if_false, policyFrame, special_eq, specialSpec,
        dstEq, afterPolicy_eq h k backed narrow dest,
        BankScan.operands_eq backed _ _ (Nat.mod_lt h.toNat (by decide : 0 < 16)), rest]
      by_cases policyMarker : ReleaseControl.policyMarker k.toNat
      · simp [policyMarker]
      · simp only [policyMarker, Bool.false_eq_true, if_false]
        by_cases bank : 0x40 ≤ k.toNat && k.toNat ≤ 0xa6 <;> simp [bank]

end RegScript.CSource.ReleaseHeader
