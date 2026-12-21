import RegScript.Nano.Directory.Field
import RegScript.Nano.Bank.Codec

namespace RegScript.NanoBase.DirectoryRead
open CandidateProbe

/-- Pointers and the program limit share the source frame with the
byte array. The zero pin zero-extends the decoder's one-byte width. -/
structure Ports (cap n : Nat) where
  reader : DirectoryCursor.Reader cap n
  position : Fin 32 → Fin n
  limit : Fin 32 → Fin n
  zero : Fin n
  keepsPos : ∀ i, reader.packet.localPin (position i) = none
  keepsLimit : ∀ i, reader.packet.localPin (limit i) = none
  keepsZero : reader.packet.localPin zero = none

private def width (p : Ports cap n) (i : Fin 32) :=
  if h : i.val < 8 then p.reader.packet.pin (Compile.wire (5 : Fin 7) (⟨i.val,h⟩ : Fin 8)) else p.zero

private def advance (p : Ports cap n) : DirectoryAdvance.Ports n := ⟨p.position,width p,p.limit⟩

private def work := (Circuit.wordProgram DirectoryAdvance.expression).size
def size (n : Nat) := n+work+33
def src (n : Nat) : Layout n (size n) := .slice 0 (by unfold size; omega)
private def scratch (n : Nat) : Layout work (size n) := .slice n (by unfold size; omega)
def cursor (n : Nat) : Layout 33 (size n) := .slice (n+work) (Nat.le_refl _)
def cursorPins (p : Ports cap n) := (List.finRange 32).reverse.map p.position

def body (p : Ports cap n) : Body (size n) :=
  .seq ((src n).link (DirectoryCursor.body p.reader (cursorPins p)))
    (.seq (DirectoryAdvance.body (advance p) (src n) (scratch n) (cursor n))
      (.branch ((cursor n).pin 32) .skip .reject))

def observe (p : Ports cap n) (f : Frame (size n)) :=
  ((Uleb.Packet.output (p.reader.packet.get ((src n).get f))).1,((bits ((cursor n).get f)).extractLsb' 0 32).toNat)

private theorem count (pins : Fin 32 → Fin n) (f : Frame n) :
    address ((List.finRange 32).reverse.map pins) 0 f = (PinnedWord.value pins f).toNat := by
  let v := PinnedWord.value pins f
  have lane (i : Fin 32) : f (pins i) = v.toNat.testBit i.val := (bits_at (fun k => f (pins k)) i).symm
  have indices : (List.finRange 32).reverse.map Fin.val = (List.range 32).reverse := by decide +kernel
  have fold := BankProgram.readRange v.toNat 32 0
  rw [←indices,List.foldl_map] at fold
  simpa only [address,List.foldl_map,lane,Nat.zero_mul,Nat.zero_add,Nat.mod_eq_of_lt v.isLt] using fold

private theorem width_eq (p : Ports cap n) (f : Frame n) (low : f p.zero = false) :
    (PinnedWord.value (width p) f).toNat = (Uleb.Packet.output (p.reader.packet.get f)).2 := by
  let b := bits (fun i : Fin 8 => p.reader.packet.get f (Compile.wire (5 : Fin 7) i))
  have same : PinnedWord.value (width p) f = (BitVec.ofNat 32 b.toNat) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [show (PinnedWord.value (width p) f).getLsbD j = f (width p ⟨j,hj⟩) from bits_at _ ⟨j,hj⟩,
      BitVec.getLsbD_ofNat]
    by_cases inByte : j<8
    · rw [show width p ⟨j,hj⟩ = p.reader.packet.pin (Compile.wire (5 : Fin 7) (⟨j,inByte⟩ : Fin 8)) by simp [width,inByte]]
      simp only [hj,decide_true,Bool.true_and]
      exact (bits_at (fun i : Fin 8 => p.reader.packet.get f (Compile.wire (5 : Fin 7) i)) ⟨j,inByte⟩).symm
    · have beyond := BitVec.getLsbD_of_ge b j (Nat.le_of_not_lt inByte)
      simp [width,inByte,low,hj,show b.toNat.testBit j=false from beyond]
  rw [same,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  rfl

private theorem off {a b n m k : Nat} (ha : a+n ≤ k) (hb : b+m ≤ k) (sep : a+n≤b ∨ b+m≤a) (i : Fin m) :
    (Layout.slice a ha).localPin ((Layout.slice b hb).pin i) = none := by
  have := i.isLt; simp [Layout.slice]; omega

private theorem chain (first : Option α) (put : α → β) (step : β → Option β) (read : β → γ)
    (expected : α → Option γ) (eqn : ∀ g, first = some g → (step (put g)).map read = expected g) :
    ((first.map put).bind step).map read = first.bind expected := by
  cases first with | none => rfl | some g => exact eqn g rfl

private theorem checkFlag (i : Fin n) (f : Frame n) :
    run (.branch i .skip .reject) f = if f i then some f else none := by
  rw [run]; cases f i <;> rfl

private theorem finish (f : α) (view : α → Nat × Nat) (c : BitVec 33)
    (value endPos live : Nat) (correct : DirectoryAdvance.observe c = if endPos≤live then some endPos else none)
    (emit : view f = (value,(c.extractLsb' 0 32).toNat)) :
    (if c.getLsbD 32 then some f else none).map view = if endPos≤live then some (value,endPos) else none := by
  unfold DirectoryAdvance.observe at correct
  by_cases yes : endPos≤live <;> cases ok : c.getLsbD 32 <;>
    simp only [yes,ok,if_true,if_false,Bool.false_eq_true,Option.some.injEq] at correct ⊢
  all_goals first | contradiction | rfl | exact congrArg some (emit.trans (congrArg (Prod.mk value) correct))

theorem body_eq (p : Ports cap n) (bs : Vector UInt8 cap) (f : Frame (size n))
    (enc : DirectoryCursor.Encoded p.reader ((src n).get f) bs)
    (zero : (src n).get f p.zero=false) (fit : (PinnedWord.value p.limit ((src n).get f)).toNat ≤ cap) :
    let input := (src n).get f
    let pos := (PinnedWord.value p.position input).toNat
    let live := (PinnedWord.value p.limit input).toNat
    (run (body p) f).map (observe p) =
      (ReleaseBatch.u32 ((bs.toList.take live).drop pos)).map (fun (v,rest) => (v,pos+(live-pos-rest.length))) := by
  let input := (src n).get f
  let pos := (PinnedWord.value p.position input).toNat
  let live := (PinnedWord.value p.limit input).toNat
  let decode := DirectoryCursor.body p.reader (cursorPins p)
  let emit := DirectoryAdvance.body (advance p) (src n) (scratch n) (cursor n)
  let check := Body.branch ((cursor n).pin 32) .skip .reject
  let next := fun g : Frame n => let v := Uleb.Packet.output (p.reader.packet.get g)
    if pos+v.2≤live then some (v.1,pos+v.2) else none
  have ref := DirectoryCursor.limited_packet p.reader (cursorPins p) bs input enc live fit
  simp only [cursorPins,count] at ref
  rw [Nat.min_eq_left (show live ≤ cap from fit)] at ref
  rw [body,run,Layout.link_eq]
  change (((run decode input).map ((src n).put f)).bind (run (.seq emit check))).map (observe p) = _
  apply Eq.trans (b := (run decode input).bind next)
  · apply chain
    intro g ran
    let bound := (src n).put f g
    have atSrc : (src n).get bound = g := (src n).get_put f g
    have kept := DirectoryCursor.other_pin p.reader (cursorPins p) input g ran
    have length : PinnedWord.value p.limit g = PinnedWord.value p.limit input := by
      apply congrArg bits; funext i; exact kept _ (p.keepsLimit i)
    have pointer : PinnedWord.value p.position g = PinnedWord.value p.position input := by
      apply congrArg bits; funext i; exact kept _ (p.keepsPos i)
    have z := (kept _ p.keepsZero).trans zero
    have apart (i : Fin n) : (scratch n).localPin ((src n).pin i) = none := off _ _ (Or.inr (by omega)) i
    have sep (i : Fin work) : (cursor n).localPin ((scratch n).pin i) = none := off _ _ (Or.inr (Nat.le_refl _)) i
    obtain ⟨h,done_,end_,other⟩ := DirectoryAdvance.body_eq (advance p) (src n) (scratch n) (cursor n) bound apart sep
    have gSame : (src n).get h = g := by
      funext i
      exact (other ((src n).pin i) (off _ _ (Or.inr (by omega)) i) (apart i)).trans (congrFun atSrc i)
    change _ = (if (PinnedWord.value p.position ((src n).get bound)).toNat+(PinnedWord.value (width p) ((src n).get bound)).toNat
      ≤ (PinnedWord.value p.limit ((src n).get bound)).toNat then
        some ((PinnedWord.value p.position ((src n).get bound)).toNat+(PinnedWord.value (width p) ((src n).get bound)).toNat)
      else none) at end_
    simp only [atSrc,length,pointer,width_eq p g z] at end_
    let v := bits ((cursor n).get h)
    have flag : h ((cursor n).pin 32) = v.getLsbD 32 := (bits_at ((cursor n).get h) 32).symm
    change (run (.seq emit check) bound).map _ = _
    rw [run,show run emit bound=some h from done_,Option.bind_some,show run check h =
      if h ((cursor n).pin 32) then some h else none from checkFlag _ h, flag]
    change (if v.getLsbD 32 then some h else none).map (observe p) = next g
    have out : DirectoryAdvance.observe v = if pos+(Uleb.Packet.output (p.reader.packet.get g)).2≤live then
        some (pos+(Uleb.Packet.output (p.reader.packet.get g)).2) else none := end_
    apply finish h (observe p) v _ _ live out
    change ((Uleb.Packet.output (p.reader.packet.get ((src n).get h))).1,_) = _
    rw [gSame]
  · simpa only [Option.bind_map,Function.comp_def,decode,cursorPins,next,pos,input,live] using ref

/-- The packet is the only source-region scratch a read may change. -/
theorem preserves (p : Ports cap n) (f g : Frame (size n)) (ran : run (body p) f = some g)
    (j : Fin n) (away : p.reader.packet.localPin j = none) : (src n).get g j = (src n).get f j := by
  let input := (src n).get f
  let parse := DirectoryCursor.body p.reader (cursorPins p)
  let emit := DirectoryAdvance.body (advance p) (src n) (scratch n) (cursor n)
  rw [body,run,Layout.link_eq] at ran
  change ((run parse input).map ((src n).put f)).bind (run (.seq emit _)) = some g at ran
  cases read : run parse input with
  | none => rw [read] at ran; contradiction
  | some a =>
    rw [read,Option.map_some,Option.bind_some,run] at ran
    let next := (src n).put f a
    have apart (i : Fin n) : (scratch n).localPin ((src n).pin i) = none := off _ _ (Or.inr (by omega)) i
    have sep (i : Fin work) : (cursor n).localPin ((scratch n).pin i) = none := off _ _ (Or.inr (Nat.le_refl _)) i
    obtain ⟨b,done_,_,same⟩ := DirectoryAdvance.body_eq (advance p) (src n) (scratch n) (cursor n) next apart sep
    rw [show run emit next = some b from done_,Option.bind_some,checkFlag] at ran
    split at ran
    · cases ran
      exact (same ((src n).pin j) (off _ _ (Or.inr (by omega)) j) (apart j)).trans
        ((congrFun ((src n).get_put f a) j).trans (DirectoryCursor.other_pin p.reader (cursorPins p) input a read j away))
    · cases ran

def numberPin (p : Ports cap n) (i : Fin 32) : Fin (size n) :=
  (src n).pin (p.reader.packet.pin (Uleb.Packet.valuePin ⟨i.val,by have := i.isLt; omega⟩))

theorem number_bit (p : Ports cap n) (f : Frame (size n)) (i : Fin 32) :
    f (numberPin p i) = (observe p f).1.testBit i.val :=
  Uleb.Packet.valuePin_eq (p.reader.packet.get ((src n).get f)) ⟨i.val,by have := i.isLt; omega⟩

theorem cursor_bit (p : Ports cap n) (f : Frame (size n)) (i : Fin 32) :
    f ((cursor n).pin ⟨i.val,by have := i.isLt; omega⟩) = (observe p f).2.testBit i.val := by
  change _ = ((bits ((cursor n).get f)).extractLsb' 0 32).getLsbD i.val
  rw [BitVec.getLsbD_extractLsb']
  simp only [i.isLt,decide_true,Bool.true_and,Nat.zero_add]
  exact (bits_at ((cursor n).get f) ⟨i.val,by have := i.isLt; omega⟩).symm

end RegScript.NanoBase.DirectoryRead
