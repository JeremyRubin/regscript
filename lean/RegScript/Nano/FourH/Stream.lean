import RegScript.Nano.FourH.Tables
import RegScript.Nano.FourH.Token
import RegScript.Nano.FourH.Window
import RegScript.FourHNativeOutput

namespace RegScript.NanoBase.Auth.Stream
open FourHWire (Code Cursor)
open FourH (Token Distance)
open FourHNative (Output history)

structure Decoder (frame cap bytes : Nat) where
  books : Tables frame bytes
  window : Window frame cap
  rawH : ∀ i, window.history.localPin (books.raw i) = none
  rawR : ∀ i, window.recent.localPin (books.raw i) = none
  litH : ∀ i, window.history.localPin (books.literal.pin i) = none
  litR : ∀ i, window.recent.localPin (books.literal.pin i) = none
  distH : ∀ i, window.history.localPin (books.distance.pin i) = none
  distR : ∀ i, window.recent.localPin (books.distance.pin i) = none

def padding (raw : Fin (8*bytes) → Fin frame) (pos : Nat) : Body frame :=
  let left := 8*bytes-pos
  if left < 8 then RawField.take raw pos left (fun v _ => if v = 0 then .skip else .reject) else .reject

theorem padding_eq (bs : ByteArray) (f : Frame frame) (raw : Fin (8*bs.size) → Fin frame)
    (input : ∀ i, f (raw i) = Symbol.bitAt bs i.val) (pos : Nat) :
    run (padding raw pos) f = (FourHWire.padding ⟨bs,pos⟩).map (fun _ => f) := by
  let cur : Cursor := ⟨bs,pos⟩
  let left := 8*bs.size-pos
  have len : cur.bytes.size*8-cur.bit = left := by change bs.size*8-pos=left; dsimp [left]; omega
  have parts : FourHWire.padding cur =
      if left < 8 then (FourHWire.bits left cur).bind (fun (v,c) => if v=0 then some ((),c) else none) else none := by
    simp only [FourHWire.padding,get,getThe,MonadStateOf.get,StateT.get,bind,StateT.bind,Option.bind_some,
      guard,pure]
    change ((if cur.bytes.size*8-cur.bit < 8 then (pure () : FourHWire.Read Unit) else failure) cur).bind _ = _
    rw [len]
    split
    · change (FourHWire.bits left cur).bind _ = _
      cases FourHWire.bits left cur with
      | none => rfl
      | some v => obtain ⟨v,c⟩ := v; by_cases zero : v=0 <;> simp only [Option.bind_some,zero,↓reduceIte] <;> rfl
    · rfl
  change run (if left < 8 then _ else _) f = (FourHWire.padding cur).map _
  rw [parts]
  by_cases fit : left < 8
  · rw [if_pos fit,RawField.take_eq bs _ pos left (by omega) _ f input,if_pos fit]
    change ((FourHWire.bits left cur).bind _) = _
    cases FourHWire.bits left cur with
    | none => rfl
    | some v => obtain ⟨v,c⟩ := v; by_cases zero : v=0 <;> simp [zero,run]
  · simp [fit,run]

/-- Each decoded command immediately updates the shared history and
recent-distance rows. The loop stops on exactly the declared length,
then verifies the final padding against the same input pins. -/
def Decoder.loop (d : Decoder frame cap bytes) (lit dist : Reader frame Nat) (left pos : Nat) : Body frame :=
  if left=0 then padding d.books.raw pos
  else token d.books.raw lit dist pos fun t end_ =>
    if _fits : 0 < t.width ∧ t.width ≤ left then
      .seq (d.window.emit (cap-left) t) (d.loop lit dist (left-t.width) end_)
    else .reject
termination_by left
decreasing_by omega

private theorem advance (cap : Nat) (s next : Output) (t : Token Distance)
    (ok : FourHNative.emitNative cap s t = some next) : next.pos = s.pos+t.width := by
  cases t with
  | literal b => simp [FourHNative.emitNative] at ok; obtain ⟨_,rfl⟩ := ok; rfl
  | copy n dist =>
    simp only [FourHNative.emitNative] at ok
    split at ok
    · cases ok; rfl
    · cases ok

private theorem nativeStep (w : Window frame cap) (s : Output) (f : Frame frame)
    (holds : w.Holds s.recent (history s.buffer s.pos) f) (bound : cap < 2^64)
    (t : Token Distance) (P : Frame frame → Prop) (current : P f)
    (keepH : ∀ g bits, P g → P (w.history.put g bits)) (keepR : ∀ g bits, P g → P (w.recent.put g bits)) :
    Option.Rel (fun g next => w.Holds next.recent (history next.buffer next.pos) g ∧ P g)
      (run (w.emit s.pos t) f) (FourHNative.emitNative cap s t) := by
  let xs := history s.buffer s.pos
  have out := w.emit_eq s.recent xs f holds bound holds.history.room t P current keepH keepR
  have relates := FourHNative.emit_eq cap s t
  cases hv : FourH.unpack s.recent t with | mk plain recent =>
    rw [hv] at out relates
    change (FourHNative.emitNative cap s t).map (fun a => (a.recent,history a.buffer a.pos)) =
      (FourH.emit cap xs plain).bind (fun ys => some (recent,ys)) at relates
    have len : xs.length = s.pos := FourHNative.history_length ..
    rw [len] at out
    cases hr : run (w.emit s.pos t) f <;> cases he : FourH.emit cap xs plain <;>
      cases hn : FourHNative.emitNative cap s t <;> simp only [hr,he,hn,Option.map_none,Option.map_some,
        Option.bind_none,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at out relates
    all_goals first | contradiction | cases out
    all_goals first | exact .none | exact .some (by simpa only [relates.1,relates.2] using (by assumption : w.Holds recent _ _ ∧ P _))

theorem Decoder.loop_eq (bs : ByteArray) (d : Decoder frame cap bs.size) (bound : cap < 2^64)
    (left pos : Nat) (s : Output) (f : Frame frame) (room : s.pos+left = cap)
    (live : d.window.Holds s.recent (history s.buffer s.pos) f) (lc dc : Code)
    (books : Tables.Ready (bs := bs) d.books lc dc f) (observe : Frame frame → Bytes)
    (last : ∀ (g : Frame frame) (st : Output), st.pos = cap → d.window.Holds st.recent (history st.buffer st.pos) g →
      observe g = (history st.buffer st.pos).reverse) :
    (run (d.loop (symbol (GroupedSymbol.wiring d.books.literal d.books.raw) 400)
      (symbol (GroupedSymbol.wiring d.books.distance d.books.raw) 37) left pos) f).map observe =
      (FourHNative.produce lc dc cap left s ⟨bs,pos⟩).map Prod.fst := by
  rw [Decoder.loop,FourHNative.produce]
  have input (i) : f (d.books.raw i) = Symbol.bitAt bs i.val := books.lit.raw i
  by_cases stop : left=0
  · simp only [if_pos stop,padding_eq bs f _ input]
    cases FourHWire.padding ⟨bs,pos⟩ with
    | none => rfl
    | some p => obtain ⟨u,c⟩ := p; exact congrArg some (last f s (by omega) live)
  · simp only [if_neg stop]
    have lit := symbol_eq bs f _ lc books.lit 400
    have dist := symbol_eq bs f _ dc books.dist 37
    rw [books.litBound] at lit
    rw [books.distBound] at dist
    have one := token_eq bs f _ input _ _ lc dc lit dist
    rw [one.1]
    cases ht : FourHWire.token lc dc ⟨bs,pos⟩ with
    | none => rfl
    | some p =>
      obtain ⟨t,⟨raw,nextPos⟩⟩ := p
      have same := one.2 _ _ _ ht
      change raw = bs at same
      subst raw
      simp only [Option.bind_some,bind]
      by_cases fits : 0 < t.width ∧ t.width ≤ left
      · simp only [dif_pos fits,run]
        have step := nativeStep d.window s f live bound t (Tables.Ready (bs := bs) d.books lc dc) books
          (fun _ bits ready => ready.preserve _ bits d.rawH d.litH d.distH)
          (fun _ bits ready => ready.preserve _ bits d.rawR d.litR d.distR)
        rw [show cap-left=s.pos by omega]
        cases he : run (d.window.emit s.pos t) f <;> cases hn : FourHNative.emitNative cap s t <;> simp only [he,hn] at step
        · rfl
        · cases step
        · cases step
        · rename_i g st
          have ⟨holds,ready⟩ := Option.rel_some_some.mp step
          have posNext := advance cap s st t hn
          exact d.loop_eq bs bound (left-t.width) nextPos st g (by omega) holds lc dc ready observe last
      · simp [fits,run]
termination_by left
decreasing_by omega

def Decoder.start (d : Decoder frame cap bytes) (pos : Nat) : Body frame :=
  d.books.read pos fun lit dist end_ =>
    .seq (d.window.history.link (History.reset cap))
      (.seq (init d.window.recent RecentRows.initial) (d.loop lit dist cap end_))

theorem Decoder.start_eq (bs : ByteArray) (d : Decoder frame cap bs.size) (bound : cap < 2^64)
    (pos : Nat) (f : Frame frame) (input : ∀ i, f (d.books.raw i) = Symbol.bitAt bs i.val)
    (observe : Frame frame → Bytes)
    (last : ∀ (g : Frame frame) (st : Output), st.pos = cap → d.window.Holds st.recent (history st.buffer st.pos) g →
      observe g = (history st.buffer st.pos).reverse) :
    (run (d.start pos) f).map observe = (FourHWire.tables ⟨bs,pos⟩).bind (fun ((lc,dc),cur) =>
      (FourHNative.produce lc dc cap cap ⟨fun _ => 0,0,{}⟩ cur).map Prod.fst) := by
  unfold Decoder.start
  apply d.books.read_eq bs f input pos _ (fun lc dc cur =>
    (FourHNative.produce lc dc cap cap ⟨fun _ => 0,0,{}⟩ cur).map Prod.fst)
  intro g lc dc p _ ready
  obtain ⟨h,clear,blank⟩ := History.reset_eq cap (d.window.history.get g)
  rw [run,Layout.link_eq,clear,Option.map_some,Option.bind_some,run,init_eq,Option.bind_some]
  let mid := d.window.history.put g h
  let fresh := d.window.recent.put mid RecentRows.initial
  have storedH : d.window.history.get fresh = h := (elsewhere _ _ d.window.offHistory _ _).trans (Layout.get_put ..)
  have storedR : d.window.recent.get fresh = RecentRows.initial := Layout.get_put ..
  have start : d.window.Holds {} [] fresh := ⟨storedH ▸ blank, by rw [storedR,RecentRows.initial_eq]⟩
  have updated := (ready.preserve _ h d.rawH d.litH d.distH).preserve _ RecentRows.initial d.rawR d.litR d.distR
  exact d.loop_eq bs bound cap p ⟨fun _ => 0,0,{}⟩ fresh (by simp) start lc dc updated observe last

end RegScript.NanoBase.Auth.Stream
