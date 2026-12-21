import RegScript.Nano.FourH.Book
import RegScript.Nano.FourH.Widths
import RegScript.FourHNativeWidths

namespace RegScript.NanoBase.Auth.Stream
open FourHWire (Code Cursor Read)

structure Tables (frame bytes : Nat) where
  raw : Fin (8*bytes) → Fin frame
  header : Region 19 7 frame
  literal : Region 400 15 frame
  distance : Region 37 15 frame
  rawHeader : ∀ i, header.localPin (raw i) = none
  rawLiteral : ∀ i, literal.localPin (raw i) = none
  rawDistance : ∀ i, distance.localPin (raw i) = none
  apart : ∀ i, distance.localPin (literal.pin i) = none

def Tables.read (t : Tables frame bytes) (pos : Nat) (next : Reader frame Nat → Reader frame Nat → Nat → Body frame) :
    Body frame :=
  metaWidths t.raw pos fun ws end_ =>
    book t.header t.raw ws fun header =>
      widths t.raw header 437 #[] end_ fun all p =>
        book t.literal t.raw (all.extract 0 400) fun lit =>
          book t.distance t.raw (all.extract 400 437) fun dist => next lit dist p

private def metaAction : Read (Array Nat) := do
  let count := 4 + (← FourHWire.bits 4)
  FourHWire.headerWidths 0 (Array.replicate 19 0) count

private theorem header_bounds (i : Nat) (ws result : Array Nat) (n : Nat) (c after : Cursor)
    (bounded : ∀ x ∈ ws, x ≤ 7) (got : FourHWire.headerWidths i ws n c = some (result,after)) :
    result.size = ws.size ∧ ∀ x ∈ result, x ≤ 7 := by
  induction n generalizing i ws c with
  | zero => cases got; exact ⟨rfl,bounded⟩
  | succ n ih =>
    rw [FourHWire.headerWidths] at got
    change (FourHWire.bits 3 c).bind _ = _ at got
    rw [FourHNative.bits_eq_peek c (by decide)] at got
    split at got
    · simp only [Option.bind_some] at got
      have b := ih _ _ _ (fun x hx => ?_) got
      · simpa using b
      · simp only [Array.set!_eq_setIfInBounds,Array.setIfInBounds] at hx
        split at hx
        · rcases Array.mem_or_eq_of_mem_set hx with old | rfl
          · exact bounded _ old
          · exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.two_pow_pos 3))
        · exact bounded x hx
    · cases got

private theorem meta_bounds (c after : Cursor) (ws : Array Nat) (got : metaAction c = some (ws,after)) :
    ws.size = 19 ∧ ∀ x ∈ ws, x ≤ 7 := by
  change (FourHWire.bits 4 c).bind _ = _ at got
  cases h : FourHWire.bits 4 c with
  | none => rw [h] at got; cases got
  | some p =>
    obtain ⟨v,c1⟩ := p
    rw [h,Option.bind_some] at got
    simpa using header_bounds 0 _ _ (4+v) c1 after (by simp) got

theorem continue_eq (bs : ByteArray) (f : Frame frame) (a : Reader frame α) (r : Read α) (rep : Correct bs f a r)
    (pos : Nat) (next : α → Nat → Body frame) (value : α → Cursor → Option β) (observe : Frame frame → β)
    (go : ∀ v c, r ⟨bs,pos⟩ = some (v,c) → c.bytes = bs → (run (next v c.bit) f).map observe = value v c) :
    (run (a pos next) f).map observe = (r ⟨bs,pos⟩).bind (fun (v,c) => value v c) := by
  rw [rep.1]
  cases h : r ⟨bs,pos⟩ with
  | none => rfl
  | some p => obtain ⟨v,c⟩ := p; exact go v c h (rep.2 _ _ _ h)

private theorem liftBind (x : Option α) (c : Cursor) (k : α × Cursor → Option β) :
    ((liftM (m := Option) x : Read α) c).bind k = x.bind (fun v => k (v,c)) := by cases x <;> rfl

private def dataAction (value : Code → Code → Cursor → Option α) (all : Array Nat) (c : Cursor) :=
  (FourHWire.codeTable (all.extract 0 400) 15).bind fun l =>
    (FourHWire.codeTable (all.extract 400 437) 15).bind fun d => value l d c

private def buildAction (value : Code → Code → Cursor → Option α) (ws : Array Nat) (c : Cursor) :=
  (FourHWire.codeTable ws 7).bind fun hdr =>
    (FourHWire.readWidths hdr 437 #[] c).bind fun (all,c2) => dataAction value all c2

private theorem tableActions (c : Cursor) (value : Code → Code → Cursor → Option α) :
    (FourHWire.tables c).bind (fun ((l,d),r) => value l d r) =
      (metaAction c).bind (fun (ws,c1) => buildAction value ws c1) := by
  simp only [FourHWire.tables,metaAction,buildAction,dataAction,bind,StateT.bind,Option.bind_assoc,liftBind,
    pure,StateT.pure,Option.bind_some]

private theorem small {ws : Array Nat} (n : Nat) (fit : n < 2^64) (bounded : ∀ x ∈ ws, x ≤ n) :
    ws.all (fun x => x < 2^64) := by
  apply Array.all_eq_true.mpr; intro i hi
  exact decide_eq_true (Nat.lt_of_le_of_lt (bounded _ (Array.getElem_mem hi)) fit)

structure Tables.Ready {bs : ByteArray} (t : Tables frame bs.size) (lc dc : Code) (f : Frame frame) : Prop where
  lit : GroupedSymbol.Represents (bs := bs) (GroupedSymbol.wiring t.literal t.raw) lc f
  dist : GroupedSymbol.Represents (bs := bs) (GroupedSymbol.wiring t.distance t.raw) dc f
  litBound : boundedSymbol lc 400 = FourHWire.symbol lc
  distBound : boundedSymbol dc 37 = FourHWire.symbol dc

theorem Tables.Ready.preserve {bs : ByteArray} {t : Tables frame bs.size} {f : Frame frame}
    (ready : Tables.Ready (bs := bs) t lc dc f) (region : Layout k frame) (s : Frame k)
    (raw : ∀ j, region.localPin (t.raw j) = none)
    (lit : ∀ j, region.localPin (t.literal.pin j) = none)
    (dist : ∀ j, region.localPin (t.distance.pin j) = none) :
    Tables.Ready (bs := bs) t lc dc (region.put f s) :=
  ⟨preserveBook bs t.literal region t.raw f s lc ready.lit lit raw,
   preserveBook bs t.distance region t.raw f s dc ready.dist dist raw, ready.litBound,ready.distBound⟩

theorem Tables.read_eq (bs : ByteArray) (t : Tables frame bs.size) (f : Frame frame)
    (input : ∀ i, f (t.raw i) = Symbol.bitAt bs i.val)
    (pos : Nat) (next : Reader frame Nat → Reader frame Nat → Nat → Body frame)
    (value : Code → Code → Cursor → Option α) (observe : Frame frame → α)
    (go : ∀ g lc dc end_,
      (∀ j, t.header.localPin j = none → t.literal.localPin j = none → t.distance.localPin j = none → g j = f j) →
      Tables.Ready (bs := bs) t lc dc g →
      (run (next (symbol (GroupedSymbol.wiring t.literal t.raw) 400)
        (symbol (GroupedSymbol.wiring t.distance t.raw) 37) end_) g).map observe = value lc dc ⟨bs,end_⟩) :
    (run (t.read pos next) f).map observe = (FourHWire.tables ⟨bs,pos⟩).bind
      (fun ((lc,dc),c) => value lc dc c) := by
  rw [Tables.read,tableActions]
  apply continue_eq bs f _ metaAction (metaWidths_eq bs f t.raw input) pos _ (buildAction value) observe
  intro ws c1 headerRead same1
  obtain ⟨hw,hlow⟩ := meta_bounds _ _ ws headerRead
  cases c1 with | mk bytes p1 =>
    change bytes = bs at same1
    subst bytes
    unfold buildAction
    apply book_eq bs t.header t.raw f input t.rawHeader ws hw (small 7 (by decide) hlow) (by decide) (by decide)
    intro sh hdr _ _ hdrReads
    let fh := t.header.put f sh
    have rawH (i) : fh (t.raw i) = Symbol.bitAt bs i.val := by simp [fh,Layout.put,t.rawHeader,input]
    apply continue_eq bs fh _ _ (widths_eq bs fh t.raw rawH _ hdr hdrReads 437 #[]) p1 _ (dataAction value) observe
    intro all c2 widthRead same2
    have native := FourHNative.widths_eq hdr #[] 437 (⟨bs,p1⟩ : Cursor) (by decide) (by decide)
    have ⟨sz,smallAll⟩ := FourHNative.width_bounds _ #[] all _ c2 (by decide) (by simp) (native.trans widthRead)
    have bounded (a b : Nat) : ∀ x ∈ all.extract a b, x ≤ 15 := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Array.mem_extract_iff_getElem.mp hx
      exact smallAll _ (Array.getElem_mem _)
    have litSize : (all.extract 0 400).size = 400 := by simp [sz]
    have distSize : (all.extract 400 437).size = 37 := by simp [sz]
    unfold dataAction
    apply book_eq bs t.literal t.raw fh rawH t.rawLiteral _ litSize (small 15 (by decide) (bounded _ _)) (by decide) (by decide)
    intro sl lc lcBuilt lcRep _
    let fl := t.literal.put fh sl
    have rawL (i) : fl (t.raw i) = Symbol.bitAt bs i.val := by simp [fl,Layout.put,t.rawLiteral,rawH]
    apply book_eq bs t.distance t.raw fl rawL t.rawDistance _ distSize (small 15 (by decide) (bounded _ _)) (by decide) (by decide)
    intro sd dc dcBuilt dcRep _
    have sameCursor : c2 = ⟨bs,c2.bit⟩ := by cases c2; simp_all
    rw [sameCursor]
    apply go _ lc dc c2.bit
    · intro j hh hl hd
      simp [fl,fh,Layout.put,hh,hl,hd]
    · have kept := preserveBook bs t.literal t.distance t.raw fl sd lc lcRep t.apart t.rawDistance
      exact ⟨kept,dcRep,by simpa [litSize] using boundedSymbol_eq _ _ lc lcBuilt kept.shape,
        by simpa [distSize] using boundedSymbol_eq _ _ dc dcBuilt dcRep.shape⟩

end RegScript.NanoBase.Auth.Stream
