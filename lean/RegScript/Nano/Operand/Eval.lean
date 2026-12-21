import RegScript.Nano.Operand.Write

namespace RegScript.NanoBase.OperandFrame

/-- Execute the selected physical transfer without materializing row
copies beneath every inactive branch of a symbolic address decoder. -/
def evalSource (p : Inputs n cells) (src : Layout n frame) (out : Layout (Width+64) frame) (f : Frame frame) : Option (Frame frame) :=
  ((selector p (number (src.get f) p.selector)).eval (src.get f)).map (fun q => out.put f fun i => (transfer q i).read (src.get f))

def runSource (p : Inputs n cells) (src : Layout n frame) (out : Layout (Width+64) frame)
    (_apart : ∀ i, out.localPin (src.pin i)=none) (f : Frame frame) := run (source p src out) f

private def sourceImpl (p : Inputs n cells) (src : Layout n frame) (out : Layout (Width+64) frame)
    (_ : ∀ i, out.localPin (src.pin i)=none) (f : Frame frame) := evalSource p src out f

@[csimp] private theorem runSource_impl : @runSource = @sourceImpl := by
  funext n cells frame p src out apart f; exact source_eq p src out f apart

def evalWrite (w : WriteInputs frame cells) (f : Frame frame) := ((destination w).eval f).map (written w f)

def runWrite (w : WriteInputs frame cells) (_regOff : ∀ i, before w.value (w.register i))
    (_slotOff : (w.value::(List.finRange cells).map w.slots).Pairwise before) (f : Frame frame) := run (write w) f

private def writeImpl (w : WriteInputs frame cells) (_ : ∀ i, before w.value (w.register i))
    (_ : (w.value::(List.finRange cells).map w.slots).Pairwise before) (f : Frame frame) := evalWrite w f

@[csimp] private theorem runWrite_impl : @runWrite = @writeImpl := by
  funext frame cells w regOff slotOff f; exact write_eq w f regOff slotOff

theorem evalSource_eq (p : Inputs n cells) (src : Layout n frame) (out : Layout (Width+64) frame) (f : Frame frame)
    (apart : ∀ i, out.localPin (src.pin i)=none) : run (source p src out) f = evalSource p src out f := source_eq _ _ _ _ apart

theorem evalWrite_eq (w : WriteInputs frame cells) (f : Frame frame) (regOff : ∀ i, before w.value (w.register i))
    (slotOff : (w.value::(List.finRange cells).map w.slots).Pairwise before) :
    run (write w) f = evalWrite w f := write_eq w f regOff slotOff

end RegScript.NanoBase.OperandFrame
