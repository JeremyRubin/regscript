import RegScript.Execute

namespace RegScript.Refinement
open VM Wire

/-- A step consumes one decoded instruction in its current execution frame.
For IF or REPEAT, this includes executing the selected body or iterations. -/
abbrev Step (σ : Type u) := Context → ExecFrame → Instr → σ → Option σ

def execCode (step : Step σ) (ctx : Context) (frame : ExecFrame) :
    List Instr → σ → Option σ
  | [], s => some s
  | i :: rest, s => (step ctx frame i s).bind (execCode step ctx frame rest)

/-- One step either rejects on both sides, or succeeds on both and preserves
the state relation. The relation can exclude invalid implementation states. -/
def InstrAgrees (R : σ → Machine → Prop) (step : Step σ) : Prop :=
  ∀ ctx frame i s t, R s t → Option.Rel R (step ctx frame i s) (VM.execInstr ctx frame i t)

theorem bind_related {R : α → β → Prop} {S : γ → δ → Prop}
    {x : Option α} {y : Option β} {f : α → Option γ} {g : β → Option δ}
    (h : Option.Rel R x y) (next : ∀ a b, R a b → Option.Rel S (f a) (g b)) :
    Option.Rel S (x.bind f) (y.bind g) := by
  cases h with
  | none => exact .none
  | some h => exact next _ _ h

theorem execCode_related (R : σ → Machine → Prop) (step : Step σ) (h : InstrAgrees R step)
    (ctx : Context) (frame : ExecFrame) (code : List Instr) {s t} (hs : R s t) :
    Option.Rel R (execCode step ctx frame code s) (VM.execCode ctx frame code t) := by
  induction code generalizing s t with
  | nil => exact .some hs
  | cons i rest ih =>
    rw [execCode, VM.execCode]
    exact bind_related (h ctx frame i s t hs) (fun _ _ h' => ih h')

/-- A decoded-instruction interface for a second implementation. Relating a
raw bytecode engine to this interface requires showing that its instruction
boundaries, control frames and sequencing realize this execution. -/
structure LeafVM (σ : Type u) where
  scan : Bytes → ScanResult
  initial : Context → Bytes → Bytes → Nat → σ
  step : Step σ
  finish : σ → Option VM.Result

def LeafVM.evalLeaf (vm : LeafVM σ) (ctx : Context) (wire stream : Bytes) (budget : Nat) :
    Option VM.Result :=
  match vm.scan wire with
  | .malformed => none
  | .success => some .marker
  | .program code =>
    (execCode vm.step ctx (ExecFrame.start wire code) code
      (vm.initial ctx wire stream budget)).bind vm.finish

private theorem observe_eq {R : α → β → Prop} {x : Option α} {y : Option β}
    {f : α → Option γ} {g : β → Option γ} (h : Option.Rel R x y)
    (observe : ∀ a b, R a b → f a = g b) : x.bind f = y.bind g := by
  cases h with
  | none => rfl
  | some hr => exact observe _ _ hr

/-- Under scanner, initialization, instruction and final-observation
agreement, the two leaf evaluators are equal as functions on all inputs. -/
theorem evalLeaf_eq (vm : LeafVM σ) (R : σ → Machine → Prop)
    (scan : ∀ wire, vm.scan wire = Wire.scan wire)
    (initial : ∀ ctx wire stream budget,
      R (vm.initial ctx wire stream budget) { stream, work := budget })
    (step : InstrAgrees R vm.step)
    (finish : ∀ s t, R s t → vm.finish s = VM.finish t) :
    vm.evalLeaf = VM.evalLeaf := by
  funext ctx wire stream budget
  unfold LeafVM.evalLeaf VM.evalLeaf
  rw [scan]
  cases Wire.scan wire with
  | malformed | success => rfl
  | program code =>
    exact observe_eq (execCode_related R vm.step step ctx (ExecFrame.start wire code) code
      (initial ctx wire stream budget)) finish

end RegScript.Refinement
