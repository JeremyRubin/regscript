import RegScript.Nano.FourH.Reader

namespace RegScript.NanoBase.Auth.Stream
open FourHWire (Code)

/-- Read the header-alphabet in its prescribed wire permutation. -/
def headerWidths (raw : Fin (8*bytes) → Fin frame) (i : Nat) (widths : Array Nat) : Nat → Reader frame (Array Nat)
  | 0 => unit widths
  | left+1 => bindR (field raw 3) fun w => headerWidths raw (i+1) (widths.set! FourHWire.order[i]! w) left

theorem headerWidths_eq (bs : ByteArray) (f : Frame frame) (raw : Fin (8*bs.size) → Fin frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) (i : Nat) (widths : Array Nat) (left : Nat) :
    Correct bs f (headerWidths raw i widths left) (FourHWire.headerWidths i widths left) := by
  induction left generalizing i widths with
  | zero => apply unit_eq
  | succ n ih => exact bind_eq (field_eq bs f raw input 3 (by decide)) fun _ => ih _ _

def metaWidths (raw : Fin (8*bytes) → Fin frame) : Reader frame (Array Nat) :=
  bindR (field raw 4) fun count => headerWidths raw 0 (Array.replicate 19 0) (4+count)

theorem metaWidths_eq (bs : ByteArray) (f : Frame frame) (raw : Fin (8*bs.size) → Fin frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) :
    Correct bs f (metaWidths raw) (do
      let count := 4 + (← FourHWire.bits 4)
      FourHWire.headerWidths 0 (Array.replicate 19 0) count) :=
  bind_eq (field_eq bs f raw input 4 (by decide)) fun _ => headerWidths_eq bs f raw input 0 _ _

private def previous (s : Nat) (widths : Array Nat) : Reader frame Nat :=
  if s = 16 then match widths.back? with | some v => unit v | none => reject else unit 0

private theorem previous_eq (bs : ByteArray) (f : Frame frame) (s : Nat) (widths : Array Nat) :
    Correct bs f (previous s widths)
      (if s = 16 then liftM (m := Option) widths.back? else pure 0) := by
  by_cases h : s = 16
  · cases v : widths.back? <;> simp only [previous,if_pos h,v] <;> first | apply unit_eq | apply reject_eq
  · simp only [previous,if_neg h]; apply unit_eq

def widthStep (raw : Fin (8*bytes) → Fin frame) (header : Reader frame Nat) (widths : Array Nat) : Reader frame (Array Nat) :=
  bindR header fun s =>
    if s < 16 then unit (widths.push s) else
    bindR (previous s widths) fun w =>
      bindR (field raw (if s=16 then 2 else if s=17 then 3 else 7)) fun v =>
        let count := (if s=18 then 11 else 3)+v
        if widths.size+count ≤ 437 then unit (widths ++ Array.replicate count w) else reject

private theorem checked (bs : ByteArray) (f : Frame frame) (a : α) (p : Prop) [Decidable p] :
    Correct bs f (if p then unit a else reject) (do guard p; return a) := by
  by_cases ok : p
  · simp only [guard,ok,↓reduceIte]; exact unit_eq bs f a
  · simp only [guard,ok,↓reduceIte]; exact reject_eq bs f

theorem widthStep_eq (bs : ByteArray) (f : Frame frame) (raw : Fin (8*bs.size) → Fin frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) (header : Reader frame Nat) (code : Code)
    (reads : Correct bs f header (FourHWire.symbol code)) (widths : Array Nat) :
    Correct bs f (widthStep raw header widths) (FourHWire.widthStep code widths) := by
  unfold widthStep FourHWire.widthStep
  apply bind_eq reads
  intro s
  by_cases lit : s < 16
  · simp only [if_pos lit]; apply unit_eq
  · simp only [if_neg lit]
    have prev := previous_eq bs f s widths
    by_cases isPrevious : s = 16
    all_goals
      simp only [isPrevious,↓reduceIte] at prev ⊢
      apply bind_eq prev
      intro w
      apply bind_eq (field_eq bs f raw input _ (by first | decide | split <;> decide))
      intro v
      apply checked

/-- Repeat codes may span the boundary between the literal and distance
alphabets. The shared accumulator tracks the complete 437 widths. -/
def widths (raw : Fin (8*bytes) → Fin frame) (header : Reader frame Nat) : Nat → Array Nat → Reader frame (Array Nat)
  | 0, ws => if ws.size = 437 then unit ws else reject
  | fuel+1, ws => if ws.size = 437 then unit ws else bindR (widthStep raw header ws) (widths raw header fuel)

theorem widths_eq (bs : ByteArray) (f : Frame frame) (raw : Fin (8*bs.size) → Fin frame)
    (input : ∀ p, f (raw p) = Symbol.bitAt bs p.val) (header : Reader frame Nat) (g : Code)
    (reads : Correct bs f header (FourHWire.symbol g)) (fuel : Nat) (ws : Array Nat) :
    Correct bs f (widths raw header fuel ws) (FourHWire.readWidths g fuel ws) := by
  induction fuel generalizing ws with
  | zero => by_cases done_ : ws.size=437 <;> simp only [widths,FourHWire.readWidths,done_,↓reduceIte] <;> first | apply unit_eq | apply reject_eq
  | succ fuel ih =>
    by_cases done_ : ws.size=437
    · simp only [widths,FourHWire.readWidths,done_,↓reduceIte]; apply unit_eq
    · simp only [widths,FourHWire.readWidths,done_,↓reduceIte]
      exact bind_eq (widthStep_eq bs f raw input header g reads ws) ih

end RegScript.NanoBase.Auth.Stream
