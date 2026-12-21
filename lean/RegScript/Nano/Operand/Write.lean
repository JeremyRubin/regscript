import RegScript.Nano.Operand.Source
import RegScript.Nano.Storage.LiveAges
import RegScript.Nano.FourH.Book

namespace RegScript.NanoBase.OperandFrame
open Auth

structure WriteInputs (frame cells : Nat) where
  dst : Fin 8 → Fin frame
  value : Layout Width frame
  register : Fin 15 → Layout Width frame
  stackPresent : Fin frame
  width : Fin 10 → Fin frame
  variableWidth : Fin frame
  capacity : Fin 64 → Fin frame
  count : Layout 64 frame
  slots : Fin cells → Layout Width frame

def before (a : Layout n frame) (b : Layout m frame) := ∀ i, b.localPin (a.pin i) = none

private def copy (a b : Layout n frame) := a.load b (fun i => .pin i) (List.finRange n)

private theorem copy_eq (a b : Layout n frame) (off : before a b) (f : Frame frame) :
    run (copy a b) f = some (b.put f (a.get f)) := Layout.load_all a b off _ f

/-- Move toward older ages first. Each transfer then reads the row it
contained on entry, even when many adjacent rows are filled. -/
def shift (a : Layout Width frame) : List (Layout Width frame) → Body frame
  | [] => .skip
  | b::tail => .seq (shift b tail) (copy a b)

def shifted (a : Layout Width frame) : List (Layout Width frame) → Frame frame → Frame frame
  | [], f => f
  | b::tail, f => b.put (shifted b tail f) (a.get f)

theorem shifted_other (a : Layout Width frame) (rs : List (Layout Width frame)) (f : Frame frame)
    (j : Fin frame) (off : ∀ r ∈ rs, r.localPin j = none) : shifted a rs f j = f j := by
  induction rs generalizing a with
  | nil => rfl
  | cons b tail ih =>
    rw [shifted,Layout.put,off b (by simp)]; exact ih b (fun r h => off r (by simp [h]))

theorem shift_eq (a : Layout Width frame) (rs : List (Layout Width frame)) (f : Frame frame)
    (apart : (a::rs).Pairwise before) : run (shift a rs) f = some (shifted a rs f) := by
  induction rs generalizing a with
  | nil => rfl
  | cons b tail ih =>
    obtain ⟨separate,rest⟩ := List.pairwise_cons.mp apart
    rw [shift,run,ih b rest,Option.bind_some,copy_eq a b (separate b (by simp))]
    have same : a.get (shifted b tail f) = a.get f := by
      funext i; exact shifted_other b tail f (a.pin i) (fun r member => separate r (by simp [member]) i)
    rw [same]; rfl

inductive Destination where
  | register (i : Fin 15)
  | stack (count : Nat)

def pushAction (w : WriteInputs frame cells) (len : Nat) : Route frame Destination :=
  .branch w.stackPresent (.index 10 w.width 521 (fun width =>
    if len ≤ width then
      let room : Route frame Destination := .index 64 w.capacity (cells+1) (fun capacity =>
        .index 64 w.count.pin capacity (fun count => .send (.stack count)))
      if len=width then room else .branch w.variableWidth room .reject
    else .reject)) .reject

def destination (w : WriteInputs frame cells) : Route frame Destination :=
  .index 8 w.dst 16 (fun dst => .index 10 (rowSize w.value.pin) 521 (fun len =>
    if h : dst < 15 then .send (.register ⟨dst,h⟩) else pushAction w len))

def firstSlots (w : WriteInputs frame cells) (count : Nat) := ((List.finRange cells).map w.slots).take (count+1)

private def liveSlots (w : WriteInputs frame cells) (count : Nat) :=
  (liveAges cells (count+1)).map w.slots

@[csimp] private theorem firstSlots_live : @firstSlots=@liveSlots := by
  funext frame cells w count
  simp [firstSlots,liveSlots,List.map_take]

private def commitDst (w : WriteInputs frame cells) : Destination → Body frame
  | .register i => copy w.value (w.register i)
  | .stack count => .seq (shift w.value (firstSlots w count)) (Stream.init w.count (fun i => (count+1).testBit i.val))

def written (w : WriteInputs frame cells) (f : Frame frame) : Destination → Frame frame
  | .register i => (w.register i).put f (w.value.get f)
  | .stack count => w.count.put (shifted w.value (firstSlots w count) f) (fun i => (count+1).testBit i.val)

private def identity (n : Nat) : Layout n n where
  pin := id
  localPin := some
  read_pin _ := rfl
  pin_read _ _ h := (Option.some.inj h).symm

/-- Width checks have many leaves that select the same physical update.
Share each immutable row-copy body across those leaves. -/
private def transfers (w : WriteInputs frame cells) : Destination → Body frame :=
  let regs := Vector.ofFn fun i => commitDst w (.register i)
  let pushes := Vector.ofFn fun i : Fin cells => commitDst w (.stack i.val)
  fun d => match d with
    | .register i => regs[i.val]
    | .stack c => if h : c < cells then pushes[c] else commitDst w d

private theorem transfers_eq (w : WriteInputs frame cells) : transfers w = commitDst w := by
  funext d
  cases d with
  | register i => simp [transfers]
  | stack c => simp [transfers]

def write (w : WriteInputs frame cells) : Body frame := (destination w).body (identity frame) (transfers w)

theorem write_eq (w : WriteInputs frame cells) (f : Frame frame)
    (regOff : ∀ i, before w.value (w.register i))
    (slotOff : (w.value::(List.finRange cells).map w.slots).Pairwise before) :
    run (write w) f = ((destination w).eval f).map (written w f) := by
  have get : (identity frame).get f = f := rfl
  rw [write,transfers_eq,Route.body_eq,get]
  cases h : (destination w).eval f with
  | none => rfl
  | some dst =>
    cases dst with
    | register i => rw [Option.bind_some,Option.map_some,commitDst,written,copy_eq _ _ (regOff i)]
    | stack count =>
      have sub : (w.value::firstSlots w count).Sublist (w.value::(List.finRange cells).map w.slots) :=
        List.Sublist.cons_cons _ (List.take_sublist ..)
      rw [Option.bind_some,Option.map_some,commitDst,run,shift_eq _ _ _ (slotOff.sublist sub),Option.bind_some,Stream.init_eq]
      rfl

end RegScript.NanoBase.OperandFrame
