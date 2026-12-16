import RegScript.NanoSignatureStream
import RegScript.NanoTimelockCompare
import RegScript.NanoWalkPayload
import RegScript.NanoWalkFields
import RegScript.CSourceSighash
import RegScript.NanoSiteCache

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
private def selected (w : Layout width m) := slice w (40+14*256) 32 (by decide)
private def value (w : Layout width m) := slice w (40+14*256+32) Width (by decide)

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

/-- Release starts at the unsigned no-site sentinel with all seven
cache flags clear. Slot contents also match the release initialization. -/
def initializeCache (w : Layout width m) : Body m :=
  (state w).link (Product.constant fun i => decide (i.val<32))

private def readLive (raw : Layout (total s*8) m) (k : Key s) (i : Nat) : Source m :=
  if h : i<TransactionFields.width s k*8 then .pin (raw.pin (wordPin s k ⟨i,h⟩)) else .literal false

private def code (p : WalkPayload.Ports n m bs cs) (pc : Nat) := fun i => p.source.pin (p.code pc i)
private def payload (r : Layout Width m) (j : Nat) (i : Fin 8) :=
  r.pin ⟨11+8*(j%520)+i.val,by have := i.isLt; change _<4171; omega⟩

private def canonical (a : Layout Width m) (n : Nat) (k : Plan m) : Plan m :=
  if n=0 then k else .word (payload a (n-1)) 127 fun high =>
    if high≠0 then k else if n=1 then WalkValue.fail else .branch (payload a (n-2) 7) k WalkValue.fail

private def locks (p : WalkPayload.Ports n m bs cs) (s : Shape) (r : Layout (total s*8) m)
    (w : Layout width m) (short : 8≤bs) (mode : VM.CTimelock.Mode) (pc len : Nat) : Plan m :=
  if len≠3 then WalkValue.fail else
    let a := value w
    .word (code p (pc+2)) 255 fun selector => WalkValue.source p.store a short p.fee selector
      (.word (rowSize a.pin) 5 fun n => canonical a n (.action (withInput s r fun i =>
        TimelockCompare.accepts mode (readLive r .version) (readLive r .lockTime) (readLive r (.sequence i))
          (fun k => if k<8*n then .pin (payload a (k/8) ⟨k%8,by omega⟩) else .literal false))))

def lane (p : Fin n → BytePins m) : SignatureStream.Lanes m :=
  List.ofFn fun i j => .pin (p i j)

def fields (s : Shape) (ann : Option Nat) (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m) (w : Layout width m) : Part s → SignatureStream.Lanes m
  | .tx k => lane fun i j => raw.pin (pin s k i j)
  | .leaf => lane leaf
  | .annex => lane annex
  | .site => lane fun (i : Fin 4) j => (site w).pin ⟨8*i.val+j.val,by have := i.isLt; have := j.isLt; omega⟩

private def emit (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (i : Fin 7) (dst : Nat) : Plan m :=
  let row := WalkFields.row 32 fun b j => if h : 8*b+j<256 then .pin ⟨8*b+j,h⟩ else .literal false
  (Plan.action ((slot w i).load (value w) row (List.finRange Width))).seq (WalkValue.write p.store (value w) (by omega) dst)

/-- Cold digest computation reads the selected transaction and site and
writes one cache slot. Publication of its mask bit follows success. -/
def freshDigest (s : Shape) (ann : Option Nat) (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m) (w : Layout width m)
    (i : Fin s.inputs.length) (flag : UInt8) (cell : Fin 7) : Plan m :=
  match make s i ann flag with
  | none => WalkValue.fail
  | some v => SignatureStream.plan (sha w) (temp w) (fields s ann raw leaf annex w) v (slot w cell)

private def signature (p : WalkPayload.Ports n m bs cs) (s : Shape) (ann : Option Nat) (raw : Layout (total s*8) m)
    (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m) (w : Layout width m)
    (short : 8≤bs) (pc len dst : Nat) : Plan m :=
  if len≠2 then WalkValue.fail else (Plan.action (p.fee 25)).seq (.word (code p (pc+1)) 255 fun f =>
    let flag := f.toUInt8
    let index := (VM.CCrypto.sighashSlot flag).toNat
    if valid : index<7 then
      let cell : Fin 7 := ⟨index,valid⟩
      let installed := (mask w).pin ⟨index,by omega⟩
      let write := emit p w short cell dst
      let cold := WalkValue.route raw (fun j => (freshDigest s ann raw leaf annex w j flag cell).seq
        ((Plan.action (.literal installed true)).seq write)) (chosen s)
      .branch installed write cold
    else WalkValue.fail)

def change (w : Layout width m) : Body m := SiteCache.select (site w) (selected w) (mask w)

/-- The installed slot mask survives exactly when the new site equals
the old site. The selected value always becomes the current site. -/
theorem change_eq (w : Layout width m) (f : Frame m) :
    run (change w) f=some ((site w).put
      (if ∀ i,(site w).get f i=(selected w).get f i then f else (mask w).put f (fun _ => false)) ((selected w).get f)) :=
  SiteCache.select_eq _ _ _ f (slices_before _ _ _ _ _ _ _ (by omega)) (slices_before _ _ _ _ _ _ _ (by omega))

private def explicit (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (tag : Nat) :=
  let a := value w
  WalkValue.source p.store a short p.fee tag (.word (rowSize a.pin) 4 fun size =>
    let raw := fun i : Fin 32 =>
      if i.val/8<size then WalkFields.payload (SignatureStream.all Width) (size-1-i.val/8) (i.val%8) else .literal false
    .action (.seq (a.load (selected w) raw (List.finRange 32)) (change w)))

private def save (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (dst : Nat) : Plan m :=
  let row := WalkFields.row 4 fun b j => if h : 8*(3-b)+j<32 then .pin ⟨8*(3-b)+j,h⟩ else .literal false
  (Plan.action ((selected w).load (value w) row (List.finRange Width))).seq (WalkValue.write p.store (value w) (by omega) dst)

private def sigSite (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (mainSize : Fin 32 → Fin m) (here : Nat → Layout 32 m → Plan m) (pc len : Nat) : Plan m :=
  .word (code p (pc+2)) 255 fun tag => if tag<254 then
    if len=3 then explicit p w short tag else WalkValue.fail
  else
    let locate := fun tail => .word mainSize 4000000 fun size =>
      (Plan.action (p.fee (VM.units size))).seq ((here pc (selected w)).seq
        ((Plan.action (TimelockCompare.le (fun i => if h : i<32 then .pin ((selected w).pin ⟨i,h⟩) else .literal false)
          (TimelockCompare.constant 0xfffffffe) 32)).seq (tail.seq (.action (change w)))))
    if tag=255 then if len=3 then locate (.action .skip) else WalkValue.fail
    else if len=4 then .word (code p (pc+3)) 14 (fun dst => locate (save p w short dst)) else WalkValue.fail

/-- Transaction opcode arms share the authenticated program, raw
transaction and live machine state, including registers and bank zero. -/
def plan {s : Shape} {ann : Option Nat} (p : WalkPayload.Ports n m bs cs) (w : Layout width m)
    (raw : Layout (total s*8) m) (leaf : Fin 32 → BytePins m) (annex : Fin (ann.getD 0) → BytePins m)
    (short : 8≤bs) (mainSize : Fin 32 → Fin m) (here : Nat → Layout 32 m → Plan m)
    (next : UInt8 → Nat → Nat → Plan m) (h : UInt8) (pc len : Nat) : Plan m :=
  if h.toNat/16=13 then signature p s ann raw leaf annex w short pc len (h.toNat%16)
  else if h.toNat/16=11 then .word (code p (pc+1)) 255 fun
    | 0x11 => locks p s raw w short .height pc len
    | 0x12 => locks p s raw w short .blocks pc len
    | 0x1c => locks p s raw w short .time pc len
    | 0x1d => locks p s raw w short .intervals pc len
    | 0x1b => sigSite p w short mainSize here pc len
    | _ => next h pc len
  else next h pc len

end RegScript.NanoBase.WalkTransaction
