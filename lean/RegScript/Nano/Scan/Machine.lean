import RegScript.Nano.Scan.Input

namespace RegScript.NanoBase.ScanMachine
open CandidateProbe ReleaseControl

/-- All scanner inputs are original program data and binary directory
results. Used arena bytes are supplied before the BATCH saturation. -/
structure Ports (n k : Nat) where
  program : Fin n → Fin 8 → Fin k
  banks : Fin 32 → Fin k
  routines : Fin 32 → Fin k
  used : Fin 32 → Fin k
  mode : Fin k

private def work := (Circuit.wordProgram ScanSpace.expression).size
abbrev size (n k : Nat) := (k+32)+(work+RecordTape.width n)
private def src (n k : Nat) := Product.left (k+32) (work+RecordTape.width n)
def caller (n k : Nat) := (src n k).inside (Product.left k 32)
private def free (n k : Nat) := (src n k).inside (Product.right k 32)
private def store (n k : Nat) := Product.right (k+32) (work+RecordTape.width n)
private def scratch (n k : Nat) := (store n k).inside (Product.left work (RecordTape.width n))
def tape (n k : Nat) := (store n k).inside (Product.right work (RecordTape.width n))
private def data (n k : Nat) := (tape n k).inside (RecordTape.raw n)
private def inputs (p : Ports n k) : ScanInput.Pins n (k+32) where
  bytes r i := (Product.left k 32).pin (p.program r i)
  banks i := (Product.left k 32).pin (p.banks i)
  routines i := (Product.left k 32).pin (p.routines i)
  free := (Product.right k 32).pin
  mode := (Product.left k 32).pin p.mode

private def space (p : Ports n k) :=
  PinnedWord.body p.used ScanSpace.expression (caller n k) (scratch n k) (free n k)

private def reset (p : Ports n k) : Body (size n k) :=
  .branch ((caller n k).pin p.mode)
    ((tape n k).link (Product.constant (RecordTape.empty n true)))
    ((tape n k).link (Product.constant (RecordTape.empty n false)))

def body (p : Ports n k) : Body (size n k) :=
  (space p).seq ((reset p).seq (ScanInput.body (inputs p) (src n k) (data n k)))

private theorem offLeft (n m : Nat) (i : Fin n) :
    (Product.right n m).localPin ((Product.left n m).pin i)=none := by
  simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

private theorem offRight (n m : Nat) (i : Fin m) :
    (Product.left n m).localPin ((Product.right n m).pin i)=none := by
  simp [Product.left,Product.right,Layout.slice,show ¬n+i.val<n by omega]

private theorem getNone (outer : Layout m k) (inner : Layout n m) (j : Fin k)
    (h : outer.localPin j=none) : (outer.inside inner).localPin j=none := by simp [Layout.inside,h]

private theorem inside_read (outer : Layout m k) (a : Layout n m) (b : Layout h m) (i : Fin h) :
    (outer.inside a).localPin ((outer.inside b).pin i)=a.localPin (b.pin i) := by simp [Layout.inside,outer.read_pin]

theorem body_eq {bs : Bytes} (p : Ports bs.length k) (d : Directory) (mode : Bool) (f : Frame (size bs.length k))
    (bytes : ∀ i j, (caller bs.length k).get f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : (caller bs.length k).get f p.mode=mode) (banks : d.banks.length≤256) (small : d.routines.length<2^32)
    (bankEq : ∀ i, (caller bs.length k).get f (p.banks i)=d.banks.length.testBit i.val)
    (countEq : ∀ i, (caller bs.length k).get f (p.routines i)=d.routines.length.testBit i.val)
    (arena : (PinnedWord.value p.used ((caller bs.length k).get f)).toNat=d.bankBytes) :
    ∃ g, run (body p) f=some g ∧ (tape bs.length k).get g=RecordTape.input d mode bs ∧
      (caller bs.length k).get g=(caller bs.length k).get f := by
  let n := bs.length
  have scratchOff (i : Fin k) : (scratch n k).localPin ((caller n k).pin i)=none :=
    getNone _ _ _ (offLeft _ _ ((Product.left k 32).pin i))
  have freeOff (i : Fin work) : (free n k).localPin ((scratch n k).pin i)=none :=
    getNone _ _ _ (offRight _ _ ((Product.left work (RecordTape.width n)).pin i))
  have dataOff (i : Fin (k+32)) : (data n k).localPin ((src n k).pin i)=none :=
    getNone _ _ _ (getNone _ _ _ (offLeft _ _ i))
  have tapeOff (i : Fin (k+32)) : (tape n k).localPin ((src n k).pin i)=none :=
    getNone _ _ _ (offLeft _ _ i)
  obtain ⟨temp,ran,out,kept⟩ := PinnedWord.body_eq p.used ScanSpace.expression (caller n k) (scratch n k) (free n k) f scratchOff freeOff
  have unchanged : (caller n k).get temp=(caller n k).get f := by
    funext i
    apply kept _ _ (scratchOff i)
    exact (inside_read ..).trans (offLeft k 32 i)
  have avail : ∀ i : Fin 32, (free n k).get temp i=(min (520000-d.bankBytes) 1020).testBit i.val := by
    intro i
    have val := congrArg BitVec.toNat out
    rw [ScanSpace.expression_eq,arena] at val
    rw [← val]
    exact (bits_at _ i).symm
  let clean := (tape n k).put temp (RecordTape.empty n mode)
  have step : run (reset p) temp = some clean := by
    have flag : temp ((caller n k).pin p.mode) = mode := (congrFun unchanged p.mode).trans modeEq
    unfold reset; rw [run,flag]; cases mode <;> simp [clean,Layout.link_eq,n]
  have keep : (src n k).get clean=(src n k).get temp := by
    funext i; simp [clean,Layout.get,Layout.put,tapeOff]
  have keepHost (i : Fin k) : (src n k).get clean ((Product.left k 32).pin i)=(caller n k).get f i := by
    rw [keep]; exact congrFun unchanged i
  have freeBits (i : Fin 32) : (src n k).get clean ((Product.right k 32).pin i) = _ := (congrFun keep _).trans (avail i)
  have loaded := ScanInput.body_eq (inputs p) (src n k) (data n k) d mode clean dataOff
    (fun i j => (keepHost _).trans (bytes i j)) ((keepHost _).trans modeEq) banks small
    (fun i => (keepHost _).trans (bankEq i)) (fun i => (keepHost _).trans (countEq i)) freeBits
  refine ⟨(data n k).put clean (RecordPorts.data d mode bs),?_,?_,?_⟩
  · rw [body,run,show run (space p) f=some temp from ran,Option.bind_some,run,step,Option.bind_some,loaded]
  · simp [data,clean,n,RecordTape.empty_put]
  · funext i
    change (data n k).put clean _ ((src n k).pin ((Product.left k 32).pin i)) = _
    simp only [Layout.put,dataOff]
    exact keepHost i

def window (p : Ports n k) (start len : Fin 32 → Fin k) :=
  (body p).seq (RecordTape.windowBody n (tape n k) (fun i => (caller n k).pin (start i)) (fun i => (caller n k).pin (len i)))


/-- The caller keeps its input, directory words and receipt through
the entire record fill and structural scan. -/
theorem window_state {bs : Bytes} (p : Ports bs.length k) (d : Directory) (mode : Bool)
    (f : Frame (size bs.length k)) (start len : Fin 32 → Fin k) (pc w : Fin (2^32))
    (inside : pc.val+w.val≤bs.length)
    (bytes : ∀ i j, (caller bs.length k).get f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : (caller bs.length k).get f p.mode=mode) (banks : d.banks.length≤256) (small : d.routines.length<2^32)
    (bankEq : ∀ i, (caller bs.length k).get f (p.banks i)=d.banks.length.testBit i.val)
    (countEq : ∀ i, (caller bs.length k).get f (p.routines i)=d.routines.length.testBit i.val)
    (arena : (PinnedWord.value p.used ((caller bs.length k).get f)).toNat=d.bankBytes)
    (offset : ∀ i, (caller bs.length k).get f (start i)=pc.val.testBit i.val)
    (extent : ∀ i, (caller bs.length k).get f (len i)=w.val.testBit i.val) :
    Option.Rel (fun g early => ((tape bs.length k).inside (RecordTape.table bs.length)).get g =
        ProgramFrame.checkedFrame bs.length (ProgramTokens.source d mode bs) mode early ∧
        (caller bs.length k).get g=(caller bs.length k).get f)
      (run (window p start len) f)
      (ProgramFrame.accepted (ProgramTokens.range (ProgramTokens.source d mode bs) mode w pc w ⟨0,0⟩ [])) := by
  obtain ⟨g,ran,loaded,keep⟩ := body_eq p d mode f bytes modeEq banks small bankEq countEq arena
  rw [window,run,ran,Option.bind_some]
  have separate (i : Fin k) : (tape bs.length k).localPin ((caller bs.length k).pin i)=none :=
    getNone _ _ _ (offLeft _ _ ((Product.left k 32).pin i))
  have result := RecordTape.window_state bs d mode (tape bs.length k)
    (fun i => (caller bs.length k).pin (start i)) (fun i => (caller bs.length k).pin (len i)) g pc w inside
    (fun i => (congrFun keep _).trans (offset i)) (fun i => (congrFun keep _).trans (extent i))
    (fun i => separate (start i)) (fun i => separate (len i)) loaded
  have weaken {α β : Type} {x : Option α} {y : Option β} {r q : α → β → Prop}
      (h : Option.Rel r x y) (imp : ∀ v i, r v i → q v i) : Option.Rel q x y := by
    cases h with | none => exact .none | some h => exact .some (imp _ _ h)
  apply weaken result
  intro out early h
  exact ⟨h.1,(funext fun i => h.2 _ (separate i)).trans keep⟩

theorem window_eq {bs : Bytes} (p : Ports bs.length k) (d : Directory) (mode : Bool)
    (f : Frame (size bs.length k)) (start len : Fin 32 → Fin k) (pc w : Fin (2^32))
    (bytes : ∀ i j, (caller bs.length k).get f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : (caller bs.length k).get f p.mode=mode) (banks : d.banks.length≤256) (small : d.routines.length<2^32)
    (bankEq : ∀ i, (caller bs.length k).get f (p.banks i)=d.banks.length.testBit i.val)
    (countEq : ∀ i, (caller bs.length k).get f (p.routines i)=d.routines.length.testBit i.val)
    (arena : (PinnedWord.value p.used ((caller bs.length k).get f)).toNat=d.bankBytes)
    (offset : ∀ i, (caller bs.length k).get f (start i)=pc.val.testBit i.val)
    (extent : ∀ i, (caller bs.length k).get f (len i)=w.val.testBit i.val) :
    ProgramFrame.windowResult bs.length ((tape bs.length k).inside (RecordTape.table bs.length))
      (ProgramTokens.source d mode bs) mode pc w (run (window p start len) f) =
      if pc.val+w.val≤bs.length then
        ReleaseControl.scanRange d mode w pc ⟨0,0⟩ ((bs.drop pc.val).take w.val) [] Scanner.frame
      else .invalid := by
  obtain ⟨g,ran,loaded,keep⟩ := body_eq p d mode f bytes modeEq banks small bankEq countEq arena
  rw [window,run,ran,Option.bind_some]
  have separate (i : Fin k) : (tape bs.length k).localPin ((caller bs.length k).pin i)=none :=
    getNone _ _ _ (offLeft _ _ ((Product.left k 32).pin i))
  apply RecordTape.window_source
  · intro i; exact (congrFun keep _).trans (offset i)
  · intro i; exact (congrFun keep _).trans (extent i)
  · exact fun i => separate (start i)
  · exact fun i => separate (len i)
  · exact loaded

end RegScript.NanoBase.ScanMachine
