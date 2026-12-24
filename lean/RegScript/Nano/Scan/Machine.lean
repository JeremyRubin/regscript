import RegScript.Nano.Scan.Input

namespace RegScript.NanoBase.ScanMachine
open CandidateProbe ReleaseControl

abbrev Ports := ScanInput.Pins

abbrev size (n k : Nat) := k + RecordTape.width n
def caller (n k : Nat) := Product.left k (RecordTape.width n)
def tape (n k : Nat) := Product.right k (RecordTape.width n)
private def data (n k : Nat) := (tape n k).inside (RecordTape.raw n)

private def reset (p : Ports n k) : Body (size n k) :=
  .branch ((caller n k).pin p.mode)
    ((tape n k).link (Product.constant (RecordTape.empty n true)))
    ((tape n k).link (Product.constant (RecordTape.empty n false)))

def body (p : Ports n k) (start : Fin 32 → Fin k) : Body (size n k) :=
  (reset p).seq (ScanInput.body p start (caller n k) (data n k))

private theorem offLeft (n m : Nat) (i : Fin n) :
    (Product.right n m).localPin ((Product.left n m).pin i)=none := by
  simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

theorem body_eq {bs : Bytes} (p : Ports bs.length k) (d : Directory) (mode : Option Nat)
    (f : Frame (size bs.length k)) (start : Fin 32 → Fin k) (pc : Fin (2^32))
    (bytes : ∀ i j, (caller bs.length k).get f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : (caller bs.length k).get f p.mode=mode.isSome)
    (live : ScanInput.Live p ((caller bs.length k).get f) d) (position : ∀ a, mode=some a → a=pc.val)
    (offset : ∀ i, (caller bs.length k).get f (start i)=pc.val.testBit i.val) :
    ∃ g, run (body p start) f=some g ∧ (tape bs.length k).get g=RecordTape.input d mode bs ∧
      (caller bs.length k).get g=(caller bs.length k).get f := by
  let n := bs.length
  let clean := (tape n k).put f (RecordTape.empty n mode.isSome)
  have tapeOff (i : Fin k) : (tape n k).localPin ((caller n k).pin i)=none := offLeft ..
  have dataOff (i : Fin k) : (data n k).localPin ((caller n k).pin i)=none := by simp [data,Layout.inside,tapeOff]
  have step : run (reset p) f = some clean := by
    have flag : f ((caller n k).pin p.mode) = mode.isSome := modeEq
    unfold reset; rw [run,flag]; cases mode <;> simp [clean,Layout.link_eq,n]
  have keep : (caller n k).get clean=(caller n k).get f := by
    funext i; simp [clean,Layout.get,Layout.put,tapeOff]
  have loaded := ScanInput.body_eq p start (caller n k) (data n k) d mode clean dataOff
    (fun i j => (congrFun keep _).trans (bytes i j)) ((congrFun keep _).trans modeEq) (by rw [keep];exact live)
    (fun a h => by rw [keep,BatchWire.value_eq _ _ _ pc.isLt offset]; exact position a h)
  refine ⟨(data n k).put clean (RecordPorts.data d mode bs),?_,?_,?_⟩
  · rw [body,run,step,Option.bind_some,loaded]
  · simp [data,clean,n,RecordTape.empty_put]
  · funext i
    change (data n k).put clean _ ((caller n k).pin i) = _
    simp only [Layout.put,dataOff]
    exact congrFun keep i

def window (p : Ports n k) (start len : Fin 32 → Fin k) :=
  (body p start).seq (RecordTape.windowBody n (tape n k) (fun i => (caller n k).pin (start i)) (fun i => (caller n k).pin (len i)))


/-- The caller keeps its input, directory words and receipt through
the entire record fill and structural scan. -/
theorem window_state {bs : Bytes} (p : Ports bs.length k) (d : Directory) (mode : Option Nat)
    (f : Frame (size bs.length k)) (start len : Fin 32 → Fin k) (pc w : Fin (2^32))
    (inside : pc.val+w.val≤bs.length)
    (bytes : ∀ i j, (caller bs.length k).get f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : (caller bs.length k).get f p.mode=mode.isSome)
    (live : ScanInput.Live p ((caller bs.length k).get f) d) (position : ∀ a, mode=some a → a=pc.val)
    (offset : ∀ i, (caller bs.length k).get f (start i)=pc.val.testBit i.val)
    (extent : ∀ i, (caller bs.length k).get f (len i)=w.val.testBit i.val) :
    Option.Rel (fun g early => ((tape bs.length k).inside (RecordTape.table bs.length)).get g =
        ProgramFrame.checkedFrame bs.length (ProgramTokens.source d mode bs) mode.isSome early ∧
        (caller bs.length k).get g=(caller bs.length k).get f)
      (run (window p start len) f)
      (ProgramFrame.accepted (ProgramTokens.range (ProgramTokens.source d mode bs) mode.isSome w pc w ⟨0,0⟩ [])) := by
  obtain ⟨g,ran,loaded,keep⟩ := body_eq p d mode f start pc bytes modeEq live position offset
  rw [window,run,ran,Option.bind_some]
  have separate (i : Fin k) : (tape bs.length k).localPin ((caller bs.length k).pin i)=none :=
    offLeft ..
  have result := RecordTape.window_state bs d mode (tape bs.length k)
    (fun i => (caller bs.length k).pin (start i)) (fun i => (caller bs.length k).pin (len i)) g pc w inside
    (fun i => (congrFun keep _).trans (offset i)) (fun i => (congrFun keep _).trans (extent i))
    (fun i => separate (start i)) (fun i => separate (len i)) loaded live.valid
  have weaken {α β : Type} {x : Option α} {y : Option β} {r q : α → β → Prop}
      (h : Option.Rel r x y) (imp : ∀ v i, r v i → q v i) : Option.Rel q x y := by
    cases h with | none => exact .none | some h => exact .some (imp _ _ h)
  apply weaken result
  intro out early h
  exact ⟨h.1,(funext fun i => h.2 _ (separate i)).trans keep⟩

theorem window_eq {bs : Bytes} (p : Ports bs.length k) (d : Directory) (mode : Option Nat)
    (f : Frame (size bs.length k)) (start len : Fin 32 → Fin k) (pc w : Fin (2^32))
    (bytes : ∀ i j, (caller bs.length k).get f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : (caller bs.length k).get f p.mode=mode.isSome)
    (live : ScanInput.Live p ((caller bs.length k).get f) d) (position : ∀ a, mode=some a → a=pc.val)
    (offset : ∀ i, (caller bs.length k).get f (start i)=pc.val.testBit i.val)
    (extent : ∀ i, (caller bs.length k).get f (len i)=w.val.testBit i.val) :
    ProgramFrame.windowResult bs.length ((tape bs.length k).inside (RecordTape.table bs.length))
      (ProgramTokens.source d mode bs) mode.isSome pc w (run (window p start len) f) =
      if pc.val+w.val≤bs.length then
        ReleaseControl.scanRange d mode w pc ⟨0,0⟩ ((bs.drop pc.val).take w.val) [] Scanner.frame
      else .invalid := by
  obtain ⟨g,ran,loaded,keep⟩ := body_eq p d mode f start pc bytes modeEq live position offset
  rw [window,run,ran,Option.bind_some]
  have separate (i : Fin k) : (tape bs.length k).localPin ((caller bs.length k).pin i)=none :=
    offLeft ..
  apply RecordTape.window_source
  · intro i; exact (congrFun keep _).trans (offset i)
  · intro i; exact (congrFun keep _).trans (extent i)
  · exact fun i => separate (start i)
  · exact fun i => separate (len i)
  · exact loaded
  · exact live.valid

end RegScript.NanoBase.ScanMachine
