import RegScript.Nano.Values.ValueBytes
import RegScript.Nano.Program.Opcode
import RegScript.Nano.Program.PortProgram

namespace RegScript.NanoBase.ByteALU
open Std.Tactic.BVDecide ValueProgram CandidateProbe VM.CPolicyBytes

def circuit (kind : Kind) := Circuit.wordProgram (ValueBytes.output kind (.var 0) (.var 1))

private def assignment (x y : BitVec Width) : BVExpr.Assignment := .branch 1 (.leaf ⟨x⟩) (.leaf ⟨y⟩)

theorem body_eq (kind : Kind) (x y : BitVec Width) (hx : (read x).length≤520) (hy : (read y).length≤520) :
    let p := circuit kind
    (run p.body (p.input (assignment x y))).map (read ∘ p.read) = some (kind.output (read x) (read y)) := by
  dsimp only
  rw [←Option.map_map,circuit,Circuit.wordProgram_eq,Option.map_some]
  exact congrArg some (ValueBytes.output_eq kind (.var 0) (.var 1) (assignment x y) hx hy)

def compute (kind : Kind) (x y : BitVec Width) := read ((circuit kind).compute (assignment x y))

theorem compute_eq (kind : Kind) (x y : BitVec Width) (hx : (read x).length≤520) (hy : (read y).length≤520) :
    compute kind x y = kind.output (read x) (read y) := by
  rw [compute,circuit,Circuit.compute_eq]
  exact ValueBytes.output_eq kind (.var 0) (.var 1) (assignment x y) hx hy

def evaluate (kind : Kind) (x y : Bytes) :=
  if x.length≤520 ∧ y.length≤520 then
    compute kind (fromFrame (BankProgram.encodeValue 520 x)) (fromFrame (BankProgram.encodeValue 520 y))
  else Opcode.byteOutput kind x y

theorem evaluate_eq : evaluate = Kind.output := by
  funext kind x y
  unfold evaluate;split
  · rename_i fit
    rw [compute_eq,read_bank _ fit.1,read_bank _ fit.2]
    · rw [read_bank _ fit.1]; exact fit.1
    · rw [read_bank _ fit.2]; exact fit.2
  · rw [Opcode.byteOutput_eq]

@[csimp] private theorem evaluate_packed : evaluate=Opcode.byteOutput :=
  evaluate_eq.trans Opcode.byteOutput_eq.symm

/-- An opcode caller can feed either transfer buffer directly into the
byte operation and place the result into any disjoint output row. -/
def call (kind : Kind) (x y : Fin Width → Fin n) (src : Layout n frame)
    (scratch : Layout (circuit kind).size frame) (out : Layout Width frame) : Body frame :=
  (circuit kind).call src scratch out (PortProgram.wire (.branch 1 (.leaf ⟨Width,x⟩) (.leaf ⟨Width,y⟩)))

theorem call_eq (kind : Kind) (x y : Fin Width → Fin n) (src : Layout n frame)
    (scratch : Layout (circuit kind).size frame) (out : Layout Width frame) (f : Frame frame)
    (hx : (read (bits fun i => src.get f (x i))).length ≤ 520)
    (hy : (read (bits fun i => src.get f (y i))).length ≤ 520)
    (apart : ∀ i, scratch.localPin (src.pin i)=none) (off : ∀ i, out.localPin (scratch.pin i)=none) :
    ∃ g, run (call kind x y src scratch out) f=some g ∧
      read (bits (out.get g)) = kind.output (read (bits fun i => src.get f (x i))) (read (bits fun i => src.get f (y i))) ∧
      ∀ j, out.localPin j=none → scratch.localPin j=none → g j=f j := by
  let ports : Lean.RArray (PortProgram.Port n) := .branch 1 (.leaf ⟨Width,x⟩) (.leaf ⟨Width,y⟩)
  let a := PortProgram.assign (src.get f) ports
  obtain ⟨g,ran,proj,rest⟩ := Circuit.call_eq (ValueBytes.output kind (.var 0) (.var 1)) src scratch out
    (PortProgram.wire ports) f a apart off (PortProgram.wire_eq _ _)
  refine ⟨g,ran,?_,rest⟩
  have actual : bits (out.get g) = (ValueBytes.output kind (.var 0) (.var 1)).eval a :=
    BitVec.eq_of_getLsbD_eq fun i hi => (bits_at _ ⟨i,hi⟩).trans (proj ⟨i,hi⟩)
  rw [actual]; exact ValueBytes.output_eq _ _ _ _ hx hy

end RegScript.NanoBase.ByteALU
