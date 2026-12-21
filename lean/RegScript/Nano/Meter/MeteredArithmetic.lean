import RegScript.Nano.Arithmetic.Write
import RegScript.Nano.Arithmetic.Read
import RegScript.Nano.Storage.StoreEmbedding
import RegScript.Nano.Meter.ChargeFrame

namespace RegScript.NanoBase.MeteredArithmetic
open OperandFrame ArithmeticFrame

abbrev Size (n nx ny : Nat) (enter : Bool) := ArithmeticFrame.Size n nx ny + ChargeFrame.count enter

def caller : Layout (ArithmeticFrame.Size n nx ny) (Size n nx ny enter) := Product.left _ _
def scratch : Layout (ChargeFrame.count enter) (Size n nx ny enter) := Product.right _ _

private def debitPins (t : Layout TransferWidth n) (i : Fin 64) : Fin n :=
  t.pin ⟨Width+i.val,by have := i.isLt; unfold TransferWidth; omega⟩

def ports (c : Layout 129 n) : ChargeFrame.Ports (ArithmeticFrame.Size n nx ny) where
  current i := state.pin (c.pin ⟨i.val,by have := i.isLt; omega⟩)
  left := debitPins first
  right := debitPins second
  wide := wide

def meter (c : Layout 129 n) : Layout 129 (Size n nx ny enter) :=
  embedding caller (embedding state c)

private theorem adjacent (a b : Nat) : before (Product.left a b) (Product.right a b) := by
  intro i; simp [Product.left,Product.right,Layout.slice,i.isLt]

theorem before_scratch : before (caller (n:=n) (nx:=nx) (ny:=ny) (enter:=enter)) scratch := adjacent _ _

theorem after_scratch (c : Layout 129 n) :
    before (scratch (n:=n) (nx:=nx) (ny:=ny) (enter:=enter)) (meter c) :=
  outside_embedding caller (embedding state c) scratch (before_symm _ _ before_scratch)

def charge (enter : Bool) (c : Layout 129 n) : Body (Size n nx ny enter) :=
  ChargeFrame.body enter (ports c) caller scratch (meter c)

def initialCounters (c : Layout 129 n) (f : Frame (ArithmeticFrame.Size n nx ny)) :=
  ExecMeter.unpack (CandidateProbe.bits (fun i : Fin 128 => state.get f (c.pin ⟨i.val,by have := i.isLt; omega⟩)))

theorem charge_eq (enter : Bool) (c : Layout 129 n) (f : Frame (Size n nx ny enter)) :
    (run (charge enter c) f).map (ChargeFrame.counters (meter c)) =
      ArithmeticCharge.expected enter (initialCounters c (caller.get f))
        (cost first (caller.get f)) (cost second (caller.get f)) ((caller.get f) wide).toNat :=
  ChargeFrame.body_eq enter (ports c) caller scratch (meter c) f before_scratch (after_scratch c)

theorem preserved (enter : Bool) (c : Layout 129 n) (f g : Frame (Size n nx ny enter))
    (ok : run (charge enter c) f = some g) (j : Fin (ArithmeticFrame.Size n nx ny))
    (off : (embedding state c).localPin j = none) : caller.get g j = caller.get f j := by
  have rest := ChargeFrame.preserves enter (ports c) caller scratch (meter c) f g before_scratch (after_scratch c) ok
  apply rest (caller.pin j) _ (before_scratch j)
  change ((caller.localPin (caller.pin j)).bind (embedding state c).localPin) = none
  rw [caller.read_pin,Option.bind_some,off]

/-- Commit debits and arithmetic results to the caller's machine in one
program. When the control walker has charged dispatch, enter is false. -/
def body (enter : Bool) (p : ArithmeticFrame.Inputs n cells) (c : Layout 129 n)
    (s : MachineStore n banks cells) (stack : 0<banks) (lowDst highDst : CandidateProbe.BytePins n) :
    Body (Size n nx ny enter) :=
  .seq (caller.link (ArithmeticFrame.body nx ny p))
    (.seq (charge enter c) (caller.link (publish (s.embed state) stack (state.pin ∘ lowDst) (state.pin ∘ highDst))))

theorem run_eq (enter : Bool) (p : ArithmeticFrame.Inputs n cells) (c : Layout 129 n)
    (s : MachineStore n banks cells) (stack : 0<banks) (lowDst highDst : CandidateProbe.BytePins n)
    (f : Frame (Size n nx ny enter)) :
    run (body enter p c s stack lowDst highDst) f =
      (do let computed ← run (ArithmeticFrame.body nx ny p) (caller.get f)
          let charged ← run (charge enter c) (caller.put f computed)
          let final ← run (publish (s.embed state) stack (state.pin ∘ lowDst) (state.pin ∘ highDst)) (caller.get charged)
          return caller.put charged final) := by
  rw [body,run,Layout.link_eq]
  cases result : run (ArithmeticFrame.body nx ny p) (caller.get f) with
  | none => rfl
  | some computed =>
    simp only [Option.map_some,Option.bind_some,run,bind]
    cases run (charge enter c) (caller.put f computed) with
    | none => rfl
    | some charged =>
      simp only [Option.bind_some,Layout.link_eq]
      cases run (publish (s.embed state) stack (state.pin ∘ lowDst) (state.pin ∘ highDst)) (caller.get charged) <;> rfl

end RegScript.NanoBase.MeteredArithmetic
