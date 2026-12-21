import RegScript.Nano.FourH.Groups
import RegScript.Nano.FourH.Symbol
import RegScript.Nano.Control.Link

namespace RegScript.NanoBase.Auth.GroupedSymbol
open Compile BankProgram WordFrame
open FourHWire (Code Cursor)

structure Wires (frame n lim bytes : Nat) where
  raw : Fin (8*bytes) → Fin frame
  count : Fin (lim+1) → List (Fin frame)
  entry : Fin (lim+1) → Fin n → List (Fin frame)

/-- The decoder reads the same stable symbol rows populated by the
width classifier. Following the unmatched branch carries the canonical
first code to the next width. A hit passes the storage pins containing
the symbol to the caller, along with its exact ending bit position. -/
def walk (wires : Wires frame n lim bytes) (done_ : List (Fin frame) → Nat → Body frame)
    (pos w prefixVal first : Nat) : Nat → Body frame
  | 0 => .reject
  | left+1 =>
    if inside : pos < 8*bytes ∧ w < lim+1 then
      let width : Fin (lim+1) := ⟨w,inside.2⟩
      let next := fun bit : Bool =>
        let q := 2*prefixVal+bit.toNat
        selectRows (n+1) (fun count =>
          if q < first+count then
            if valid : q-first < n then done_ (wires.entry width ⟨q-first,valid⟩) (pos+1)
            else .reject
          else walk wires done_ (pos+1) (w+1) q (2*(first+count)) left)
          (wires.count width) 0
      .branch (wires.raw ⟨pos,inside.1⟩) (next true) (next false)
    else .reject

structure Represents {bs : ByteArray} (wires : Wires frame n lim bs.size) (g : Code) (f : Frame frame) : Prop where
  shape : g.size = lim+1
  raw (p : Fin (8*bs.size)) : f (wires.raw p) = Symbol.bitAt bs p.val
  count (w : Fin (lim+1)) : address (wires.count w) 0 f = g[w.val]!.size
  bound (w : Fin (lim+1)) : g[w.val]!.size ≤ n
  entry (w : Fin (lim+1)) (i : Fin n) (live : i.val < g[w.val]!.size) :
    address (wires.entry w i) 0 f = g[w.val]![i.val]!

theorem walk_eq {bs : ByteArray} (wires : Wires frame n lim bs.size) (g : Code) (f : Frame frame)
    (describes : Represents (bs := bs) wires g f)
    (done_ : List (Fin frame) → Nat → Body frame) (k : Nat → Nat → Option (Frame frame))
    (finish : ∀ w i pos, run (done_ (wires.entry w i) pos) f = k (address (wires.entry w i) 0 f) pos)
    (pos w prefixVal first left : Nat) (depth : w+left ≤ lim+1) (reached : first ≤ 2*prefixVal) :
    run (walk wires done_ pos w prefixVal first left) f =
      (FourHWire.walkSymbol g w prefixVal first left ⟨bs,pos⟩).bind (fun (s,c) => k s c.bit) := by
  induction left generalizing pos w prefixVal first with
  | zero => rfl
  | succ left ih =>
    have wfit : w < lim+1 := by omega
    let width : Fin (lim+1) := ⟨w,wfit⟩
    rw [FourHWire.walkSymbol]
    simp only [bind,StateT.bind]
    rw [Symbol.oneBit,walk]
    by_cases fits : pos < 8*bs.size
    · rw [dif_pos ⟨fits,wfit⟩,run,describes.raw,if_pos fits]
      let bit := Symbol.bitAt bs pos
      let q := 2*prefixVal+bit.toNat
      let count := g[w]!.size
      let next := fun b : Bool =>
        let p := 2*prefixVal+b.toNat
        selectRows (n+1) (fun sz =>
          if p < first+sz then
            if h : p-first < n then done_ (wires.entry width ⟨p-first,h⟩) (pos+1)
              else .reject
          else walk wires done_ (pos+1) (w+1) p (2*(first+sz)) left) (wires.count width) 0
      change (if bit then run (next true) f else run (next false) f) = _
      have select : (if bit then run (next true) f else run (next false) f) = run (next bit) f := by
        cases bit <;> rfl
      rw [select]
      simp only [next,selectRows_eq,describes.count]
      have cap : g[w]!.size < n+1 := Nat.lt_succ_of_le (describes.bound width)
      simp only [show width.val = w from rfl,if_pos cap]
      change run (if q < first+count then (if h : q-first < n then done_ (wires.entry width ⟨q-first,h⟩) (pos+1)
          else .reject) else walk wires done_ (pos+1) (w+1) q (2*(first+count)) left) f =
        ((if q < first+count then pure (g[w]![q-first]!) else
          FourHWire.walkSymbol g (w+1) q (2*(first+count)) left) (⟨bs,pos+1⟩ : Cursor)).bind _
      by_cases hit : q < first+count
      · have low : first ≤ q := by dsimp [q]; omega
        have valid : q-first < count := by omega
        have idx : q-first < n := Nat.lt_of_lt_of_le valid (describes.bound width)
        rw [if_pos hit,dif_pos idx,if_pos hit,finish,describes.entry width ⟨q-first,idx⟩ valid]
        rfl
      · rw [if_neg hit,if_neg hit]
        exact ih (pos+1) (w+1) q (2*(first+count)) (by omega) (by omega)
    · simp [fits,run]

def body (wires : Wires frame n lim bytes) (pos : Nat) (done_ : List (Fin frame) → Nat → Body frame) : Body frame :=
  walk wires done_ pos 1 0 0 lim

theorem body_eq {bs : ByteArray} (wires : Wires frame n lim bs.size) (g : Code) (f : Frame frame)
    (describes : Represents (bs := bs) wires g f) (pos : Nat) (done_ : List (Fin frame) → Nat → Body frame)
    (k : Nat → Nat → Option (Frame frame))
    (finish : ∀ w i end_, run (done_ (wires.entry w i) end_) f = k (address (wires.entry w i) 0 f) end_) :
    run (body wires pos done_) f = (FourHWire.symbol g ⟨bs,pos⟩).bind (fun (s,c) => k s c.bit) := by
  unfold body FourHWire.symbol
  rw [describes.shape,Nat.add_sub_cancel]
  exact walk_eq wires g f describes done_ k finish pos 1 0 0 lim (by omega) (by decide)

def read (wires : Wires frame n lim bytes) (pos bound : Nat) (next : Nat → Nat → Body frame) : Body frame :=
  body wires pos fun symbol end_ => selectRows bound (fun v => next v end_) symbol 0

theorem read_eq {bs : ByteArray} (wires : Wires frame n lim bs.size) (g : Code) (f : Frame frame)
    (rep : Represents (bs := bs) wires g f) (pos bound : Nat) (next : Nat → Nat → Body frame) :
    run (read wires pos bound next) f = (FourHWire.symbol g ⟨bs,pos⟩).bind
      (fun (v,c) => if v < bound then run (next v c.bit) f else none) := by
  unfold read
  apply body_eq wires g f rep pos _ (fun v e => if v < bound then run (next v e) f else none)
  intro w i end_
  exact selectRows_eq ..

/-- Map a grouped table into the shared wire decoder frame. Raw bits
can live anywhere outside that table, including a packed witness row. -/
def wiring (region : Layout (rows (Groups.capacity n lim)*64) frame) (raw : Fin (8*bytes) → Fin frame) :
    Wires frame n lim bytes where
  raw := raw
  count w := (pins (Groups.count n w)).map region.pin
  entry w i := (pins (Groups.index w i)).map region.pin

theorem represents {bs : ByteArray} (widths : Array Nat) (g : Code)
    (region : Layout (rows (Groups.capacity widths.size lim)*64) frame) (f : Frame frame)
    (raw : Fin (8*bs.size) → Fin frame) (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val)
    (table : Groups.Holds widths lim widths.size g (region.get f)) :
    Represents (bs := bs) (wiring region raw) g f := by
  have read (r : Fin (rows (Groups.capacity widths.size lim))) :
      address ((pins r).map region.pin) 0 f = number (view (region.get f) r) := by
    rw [← address_eq]; simp [address,List.foldl_map,Layout.get]
  exact ⟨table.shape,input,fun w => (read _).trans (table.used w),table.prior,
    fun w i h => (read _).trans (table.data w i h)⟩

/-- Classify raw width rows, check Kraft equality, and pass the live
table frame directly to a consumer. The theorem covers arbitrary
disjoint allocations of the table and raw stream. -/
def build (region : Layout (rows (Groups.capacity n lim)*64) frame) (next : Body frame) : Body frame :=
  .seq (region.link (Groups.body n lim)) next

theorem build_eq {bs : ByteArray} (widths : Array Nat) (lim : Nat)
    (region : Layout (rows (Groups.capacity widths.size lim)*64) frame) (f : Frame frame)
    (raw : Fin (8*bs.size) → Fin frame) (disjoint : ∀ p, region.localPin (raw p) = none)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val)
    (ready : Groups.Holds widths lim 0 (Array.replicate (lim+1) #[]) (region.get f))
    (size : widths.size < 2^64) (bound : 2*2^lim < 2^64)
    (next : Body frame) (result : Code → Option α) (observe : Frame frame → α)
    (uses : ∀ g s, FourHWire.codeTable widths lim = some g → Represents (bs := bs) (wiring region raw) g (region.put f s) →
      (run next (region.put f s)).map observe = result g) :
    (run (build region next) f).map observe = (FourHWire.codeTable widths lim).bind result := by
  have related := Groups.body_state widths lim (region.get f) ready size bound
  rw [build,run,region.link_eq]
  cases ran : run (Groups.body widths.size lim) (region.get f) <;>
    cases parsed : FourHWire.codeTable widths lim <;> simp only [ran,parsed] at related
  · rfl
  · cases related
  · cases related
  · rename_i s g
    simp only [Option.map_some,Option.bind_some]
    apply uses g s parsed
    have rep := Option.rel_some_some.mp related
    exact represents widths g region _ raw (fun p => by simp [Layout.put,disjoint,input])
      (by simpa using rep)

def buildRead (region : Layout (rows (Groups.capacity n lim)*64) frame) (raw : Fin (8*bytes) → Fin frame)
    (pos bound : Nat) (next : Nat → Nat → Body frame) : Body frame :=
  build region (read (wiring region raw) pos bound next)

theorem buildRead_eq {bs : ByteArray} (widths : Array Nat) (lim : Nat)
    (region : Layout (rows (Groups.capacity widths.size lim)*64) frame) (f : Frame frame)
    (raw : Fin (8*bs.size) → Fin frame) (disjoint : ∀ p, region.localPin (raw p) = none)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val)
    (ready : Groups.Holds widths lim 0 (Array.replicate (lim+1) #[]) (region.get f))
    (size : widths.size < 2^64) (bound : 2*2^lim < 2^64)
    (pos maxSymbol : Nat) (next : Nat → Nat → Body frame) (observe : Frame frame → α)
    (result : Nat → Nat → Option α)
    (end_ : ∀ s v endPos, (run (next v endPos) (region.put f s)).map observe = result v endPos) :
    (run (buildRead region raw pos maxSymbol next) f).map observe =
      (FourHWire.codeTable widths lim).bind (fun code => (FourHWire.symbol code ⟨bs,pos⟩).bind
        (fun (v,c) => if v < maxSymbol then result v c.bit else none)) := by
  apply build_eq widths lim region f raw disjoint input ready size bound
  intro g s _ rep
  rw [read_eq _ _ _ rep]
  cases FourHWire.symbol g ⟨bs,pos⟩ with
  | none => rfl
  | some pair =>
    obtain ⟨v,c⟩ := pair
    simp only [Option.bind_some]
    split
    · apply end_
    · rfl

end RegScript.NanoBase.Auth.GroupedSymbol
