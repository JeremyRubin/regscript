import RegScript.Nano.Signature.Stream
import RegScript.Nano.Transaction.TimelockInput
import RegScript.Nano.Walk.Payload
import RegScript.Nano.Walk.Fields
import RegScript.CSource.Value.Cache
import RegScript.Nano.Hashing.CacheFill
import RegScript.Nano.Hashing.DigestOutput

namespace RegScript.NanoBase.WalkTransaction
open OperandFrame CandidateProbe ControlBranch TransactionFields SignatureTemplate

abbrev stateWidth := 32+8+7*256+7*256+32+Width
abbrev width := stateWidth+WalkSha.width

private def state (w : Layout width m) := w.inside (Product.left stateWidth WalkSha.width)
def sha (w : Layout width m) := w.inside (Product.right stateWidth WalkSha.width)
private def slice (w : Layout width m) (k n : Nat) (fits : k+n≤stateWidth) := (state w).inside (Layout.slice k fits : Layout n stateWidth)

def site (w : Layout width m) := slice w 0 32 (by decide)
def mask (w : Layout width m) := slice w 32 8 (by decide)
def slot (w : Layout width m) (i : Fin 7) := slice w (40+256*i.val) 256 (by have := i.isLt; unfold stateWidth; omega)
def temp (w : Layout width m) (i : Fin 7) := slice w (40+7*256+256*i.val) 256 (by have := i.isLt; unfold stateWidth; omega)
def nextSite (w : Layout width m) := slice w (40+14*256) 32 (by decide)
def valueRow (w : Layout width m) := slice w (40+14*256+32) Width (by decide)

private theorem slices_before (w : Layout width m) (x y a b : Nat) (xa : x+a≤stateWidth) (yb : y+b≤stateWidth)
    (apart : x+a≤y ∨ y+b≤x) : before (slice w x a xa) (slice w y b yb) := by
  intro i
  have hi := i.isLt
  have gap : ¬(y≤x+i.val ∧ x+i.val<y+b) := by omega
  simp [slice,Layout.inside,(state w).read_pin,Layout.slice,gap]

theorem sha_slice (w : Layout width m) (x a : Nat) (fit : x+a≤stateWidth) : before (sha w) (slice w x a fit) := by
  intro i
  simp [sha,slice,state,Layout.inside,Product.left,Product.right,Layout.slice,w.read_pin] <;> omega

theorem work_temp (w : Layout width m) (i : Fin 7) : before (sha w) (temp w i) := sha_slice w _ _ _
theorem work_slot (w : Layout width m) (i : Fin 7) : before (sha w) (slot w i) := sha_slice w _ _ _
theorem site_work (w : Layout width m) : before (site w) (sha w) := before_symm _ _ (sha_slice w _ _ _)
theorem site_temp (w : Layout width m) (i : Fin 7) : before (site w) (temp w i) := slices_before _ _ _ _ _ _ _ (by omega)
theorem temp_pair (w : Layout width m) (i j : Fin 7) (off : i≠j) : before (temp w i) (temp w j) :=
  slices_before _ _ _ _ _ _ _ (by have diff : i.val≠j.val := fun e => off (Fin.ext e); omega)

theorem off_sha (w : Layout width m) (j : Fin m) (h : w.localPin j=none) : (sha w).localPin j=none := by
  simp [sha,Layout.inside,h]
theorem off_temp (w : Layout width m) (i : Fin 7) (j : Fin m) (h : w.localPin j=none) : (temp w i).localPin j=none := by
  simp [temp,slice,state,Layout.inside,h]

/-- The cache miss writes a slot, seven temporary digests and one
compressor. Other resident slots, site and mask are outside this set. -/
def retained (w : Layout width m) (cell : Fin 7) (p : Layout k m) :=
  before p (slot w cell) ∧ before p (sha w) ∧ ∀ i,before p (temp w i)

theorem site_retained (w : Layout width m) (cell : Fin 7) : retained w cell (site w) :=
  ⟨slices_before _ _ _ _ _ _ _ (by omega),site_work w,site_temp w⟩

theorem mask_retained (w : Layout width m) (cell : Fin 7) : retained w cell (mask w) :=
  ⟨slices_before _ _ _ _ _ _ _ (by omega),before_symm _ _ (sha_slice w _ _ _),fun _ => slices_before _ _ _ _ _ _ _ (by omega)⟩

theorem slot_retained (w : Layout width m) (cell other : Fin 7) (off : cell≠other) : retained w cell (slot w other) :=
  ⟨slices_before _ _ _ _ _ _ _ (by have diff : cell.val≠other.val := fun e => off (Fin.ext e); omega),
   before_symm _ _ (work_slot w other),fun i => slices_before _ _ _ _ _ _ _ (by have := other.isLt; omega)⟩

theorem site_mask (w : Layout width m) : before (site w) (mask w) := slices_before _ _ _ _ _ _ _ (by omega)
theorem slot_mask (w : Layout width m) (i : Fin 7) : before (slot w i) (mask w) := slices_before _ _ _ _ _ _ _ (by omega)

/-- Release starts at the unsigned no-site sentinel with all seven
cache flags clear. Slot contents also match the release initialization. -/
def initializeCache (w : Layout width m) : Body m :=
  (state w).link (Product.constant fun _ => false)

def code (p : WalkPayload.Ports n m bs cs) (pc : Nat) := fun i => p.source.pin (p.code pc i)
def operandByte (r : Layout Width m) (j : Nat) (i : Fin 8) :=
  r.pin ⟨11+8*(j%520)+i.val,by have := i.isLt; change _<4171; omega⟩

def lockHeader : VM.CTimelock.Mode → UInt8
  | .height => 0x56
  | .blocks => 0x57
  | .time => 0x58
  | .intervals => 0x59

def locks (p : WalkPayload.Ports n m bs cs) (s : Shape) (r : Layout (total s*8) m)
    (w : Layout width m) (short : 8≤bs) (mode : VM.CTimelock.Mode) (pc len : Nat) : Plan m :=
  if len≠2 then WalkValue.fail else
    let a := valueRow w
    .word (code p (pc+1)) 255 fun selector => WalkValue.source p.store a short p.fee selector
      (.word (rowSize a.pin) 5 fun n => TimelockCompare.check s r (operandByte a) n mode)

def lane (p : Fin n → BytePins m) : SignatureStream.Lanes m :=
  List.ofFn fun i j => .pin (p i j)

def fields (s : Shape) (ann : Option Nat) (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m) (w : Layout width m) : Part s → SignatureStream.Lanes m
  | .tx k => lane fun i j => raw.pin (pin s k i j)
  | .leaf => lane leaf
  | .annex => lane annex
  | .site => lane fun (i : Fin 4) j => (site w).pin ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

def emit (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (i : Fin 7) (dst : Nat) : Plan m :=
  DigestOutput.plan p.store (slot w i) (valueRow w) (by omega) dst

theorem slot_row (w : Layout width m) (i : Fin 7) : before (slot w i) (valueRow w) :=
  slices_before _ _ _ _ _ _ _ (by have := i.isLt; omega)
theorem site_row (w : Layout width m) : before (site w) (valueRow w) := slices_before _ _ _ _ _ _ _ (by omega)
theorem mask_row (w : Layout width m) : before (mask w) (valueRow w) := slices_before _ _ _ _ _ _ _ (by omega)

private theorem includes {l : Layout k m} (w : Layout width m) (x a : Nat) (fit : x+a≤stateWidth)
    (separate : before w l) : before (slice w x a fit) l :=
  fun i => separate (((Product.left stateWidth WalkSha.width).inside (Layout.slice x fit)).pin i)

theorem row_before (w : Layout width m) (l : Layout k m) (off : before w l) : before (valueRow w) l := includes w _ _ _ off
theorem slot_before (w : Layout width m) (l : Layout k m) (off : before w l) (i : Fin 7) : before (slot w i) l := includes w _ _ _ off
theorem site_before (w : Layout width m) (l : Layout k m) (off : before w l) : before (site w) l := includes w _ _ _ off
theorem mask_before (w : Layout width m) (l : Layout k m) (off : before w l) : before (mask w) l := includes w _ _ _ off

theorem off_slot (w : Layout width m) (i : Fin 7) (j : Fin m) (h : w.localPin j=none) : (slot w i).localPin j=none := by
  simp [slot,slice,state,Layout.inside,h]
theorem off_mask (w : Layout width m) (j : Fin m) (h : w.localPin j=none) : (mask w).localPin j=none := by
  simp [mask,slice,state,Layout.inside,h]

theorem off_row (w : Layout width m) (j : Fin m) (h : w.localPin j=none) : (valueRow w).localPin j=none := by
  simp [valueRow,slice,state,Layout.inside,h]

/-- Cold digest computation reads the selected transaction and site and
writes one cache slot. Publication of its mask bit follows success. -/
def freshDigest (s : Shape) (ann : Option Nat) (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m) (w : Layout width m)
    (i : Fin s.inputs.length) (flag : UInt8) (cell : Fin 7) : Plan m :=
  match make s i ann flag with
  | none => WalkValue.fail
  | some v => SignatureStream.plan (sha w) (temp w) (fields s ann raw leaf annex w) v (slot w cell)

/-- Fetch from the live cache, computing from the transaction pins
only on a miss. The caller writes the selected slot after this plan. -/
def fetch (s : Shape) (ann : Option Nat) (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m)
    (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m) (flag : UInt8) (cell : Fin 7) :=
  SiteCache.fill (mask w) cell
    (WalkValue.route raw (fun j => freshDigest s ann raw leaf a w j flag cell) (chosen s))

def positionBits (v : Nat) : Frame 32 := fun i => v.testBit i.val

def change (w : Layout width m) : Body m := SiteCache.select (site w) (nextSite w) (mask w)

/-- The installed slot mask survives exactly when the new site equals
the old site. The selected value always becomes the current site. -/
theorem change_eq (w : Layout width m) (f : Frame m) :
    run (change w) f=some ((site w).put
      (if ∀ i,(site w).get f i=(nextSite w).get f i then f else (mask w).put f (fun _ => false)) ((nextSite w).get f)) :=
  SiteCache.select_eq _ _ _ f (slices_before _ _ _ _ _ _ _ (by omega)) (slices_before _ _ _ _ _ _ _ (by omega))

theorem change_source (w : Layout width m) (f : Frame m) :
    (run (change w) f).map (SiteCache.view (site w) (mask w) (slot w))=
      some (CSource.Sighash.select (SiteCache.physical (site w) (mask w) (slot w) f) ⟨bits ((nextSite w).get f)⟩).view :=
  SiteCache.select_source _ _ _ _ f (slices_before _ _ _ _ _ _ _ (by omega)) (slices_before _ _ _ _ _ _ _ (by omega))
    (before_symm _ _ (site_mask w)) (fun i => before_symm _ _ (site_retained w i).1) (slot_mask w) _ rfl

def setPosition (w : Layout width m) (v : Nat) : Body m :=
  ((nextSite w).link (Product.constant (positionBits v))).seq (change w)

/-- The operand names either a literal or one register row. Read the
complete type byte before the destination or cache can be changed. -/
def typePlan (p : WalkPayload.Ports n m bs cs) (operand : UInt8) (next : UInt8 → Plan m) : Plan m :=
  let src := operand &&& 0xbf
  if h : 0x10 ≤ src.toNat ∧ src.toNat < 0x1f then
    let row := p.store.inside ((StoreFrame.store bs cs).register ⟨src.toNat-16,by omega⟩)
    .word (rowSize row.pin) 1 fun len =>
      if len=1 then .word (operandByte row 0) 255 fun b => next b.toUInt8
      else WalkValue.fail
  else next src

def signature (p : WalkPayload.Ports n m bs cs) (s : Shape) (ann : Option Nat) (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m) (w : Layout width m)
    (short : 8≤bs) (pc len dst : Nat) : Plan m :=
  if len≠2 then WalkValue.fail else (p.fee.plan 25).seq (.word (code p (pc+1)) 255 fun f =>
    typePlan p f.toUInt8 fun flag =>
      let index := (VM.CCrypto.sighashSlot flag).toNat
      if valid : index<7 then
        let cell : Fin 7 := ⟨index,valid⟩
        (.action (setPosition w (VM.codePosition pc f.toUInt8)) : Plan m).seq
          ((fetch s ann raw leaf a w flag cell).seq (emit p w short cell dst))
      else WalkValue.fail)

theorem row_next (w : Layout width m) : before (valueRow w) (nextSite w) :=
  slices_before _ _ _ _ _ _ _ (by omega)
theorem site_next (w : Layout width m) : before (site w) (nextSite w) :=
  slices_before _ _ _ _ _ _ _ (by omega)
theorem mask_next (w : Layout width m) : before (mask w) (nextSite w) :=
  slices_before _ _ _ _ _ _ _ (by omega)
theorem slot_next (w : Layout width m) (i : Fin 7) : before (slot w i) (nextSite w) :=
  slices_before _ _ _ _ _ _ _ (by have := i.isLt;omega)
theorem off_next (w : Layout width m) (j : Fin m) (h : w.localPin j=none) : (nextSite w).localPin j=none := by
  simp [nextSite,slice,state,Layout.inside,h]
theorem off_site (w : Layout width m) (j : Fin m) (h : w.localPin j=none) : (site w).localPin j=none := by
  simp [site,slice,state,Layout.inside,h]

/-- Transaction opcode arms share the authenticated program, raw
transaction and live machine state, including registers and bank zero. -/
def plan {s : Shape} {ann : Option Nat} (p : WalkPayload.Ports n m bs cs) (w : Layout width m)
    (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m)
    (short : 8≤bs)
    (next : UInt8 → Nat → Nat → Plan m) (h : UInt8) (pc len : Nat) : Plan m :=
  if h.toNat/16=13 then signature p s ann raw leaf annex w short pc len (h.toNat%16)
  else if h.toNat/16=5 then match h with
    | 0x56 => locks p s raw w short .height pc len
    | 0x57 => locks p s raw w short .blocks pc len
    | 0x58 => locks p s raw w short .time pc len
    | 0x59 => locks p s raw w short .intervals pc len
    | _ => next h pc len
  else next h pc len

/-- A SIGHASH family tag routes independently of the policy extension. -/
theorem signature_route {s : Shape} {ann : Option Nat} (p : WalkPayload.Ports n m bs cs) (w : Layout width m)
    (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m) (a : Fin (ann.getD 0) → BytePins m)
    (short : 8≤bs)
    (fallback : UInt8 → Nat → Nat → Plan m) (h : UInt8) (pc len : Nat) (family : h.toNat/16=13) :
    plan p w raw leaf a short fallback h pc len=signature p s ann raw leaf a w short pc len (h.toNat%16) := by
  unfold plan;rw [if_pos family]

end RegScript.NanoBase.WalkTransaction
