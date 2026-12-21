import RegScript.CSourcePolicyExecCursor
import RegScript.CSourceValueOperations

namespace RegScript.CSource.PolicyExec
open VM MixedExec ByteValues

def byteOp (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (kind : UInt8) :=
  inputs e s ord (kind ≤ limit) fun a b next => do
    let w ← pay (Charge.spanUnits e.abi (borrowLen a + borrowLen b) PolicyBytes.rules.divisor) next.work
    let len := if borrowLen a > borrowLen b then borrowLen a else borrowLen b
    guard (len ≤ 520)
    writeBytes e {next with work := w} dst (output kind len (a.bytes next.cells.memory) (b.bytes next.cells.memory))

theorem keepsByteOp (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) (kind : UInt8) :
    KeepsSpan s (byteOp e s ord dst kind) := by
  apply keepsInputs
  intro a b t
  apply keepBind
  intro w
  exact keepBind _ _ fun _ => keepsWrite _ _ _ _

theorem byteOp_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat)
    (k : CPolicyBytes.Kind) (a b : UInt8) (tail : Bytes) (frame : ExecFrame) (offset : Nat)
    {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = (if k.binary then [a,b] else [a]) ++ tail)
    (ordinal : ord.map UInt8.toNat = frame.ordinals.head?) :
    Option.Rel (Post e tail sizeMax budget) (byteOp e s ord dst k.code)
      (policy e.ctx frame offset dst (CPolicyBytes.args k a b) (view e s)) := by
  rw [CPolicyBytes.policy_eq, ← ordinal]
  unfold byteOp
  rw [binary_eq]
  apply inputs_eq e s ord k.binary a b tail good wire
  intro code x y bx bys endCode valid vx vy ex ey boundX boundY unary
  rw [borrowLen_eq vx, borrowLen_eq vy, ex, ey, show PolicyBytes.rules.divisor = 8 from rfl,
    spanUnits_pair _ _ (by omega)]
  apply relBind (pay_eq e {s with code} _ valid small)
  intro w vm h
  have n : (if bx.length > bys.length then bx.length else bys.length) = max bx.length bys.length := by
    split <;> omega
  have bounded : max bx.length bys.length ≤ 520 := by change _ ≤ 520; omega
  simp only [n, guard, bounded, ↓reduceIte, pure, bind, Option.bind_some, ← h.2, byte_eq k bx bys unary]
  simpa only [endCode] using writeBytes_eq e {s with code, work := w} dst (k.output bx bys) h.1

end RegScript.CSource.PolicyExec
