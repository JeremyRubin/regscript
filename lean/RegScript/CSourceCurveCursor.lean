import RegScript.CSourceCurveExec
import RegScript.CSourcePolicyExecLiteral

namespace RegScript.CSource.CurveExec
open MixedExec PolicyExec

private theorem many_span (f : Operand.Fetch σ) (l : CellWrite.Layout) (m : CellWrite.Memory σ)
    (ord : Option UInt8) (program : Bytes) (n : Nat) (r : Reader) {vs next}
    (got : Operand.readMany f l m ord program n r = some (vs,next)) : next.toSpan = r.toSpan := by
  induction n generalizing r vs next with
  | zero => cases got; rfl
  | succ n ih =>
    simp only [Operand.readMany, Operand.call] at got
    cases read : r.byte? program with
    | none => simp [read] at got
    | some pair =>
      obtain ⟨b,mid⟩ := pair
      simp only [read, bind, Option.bind_eq_some_iff, Prod.exists] at got
      obtain ⟨_, _, _, rest, more, eq⟩ := got
      cases eq
      exact (ih mid more).trans (Literal.byteSpan read)

theorem schnorr_span (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :
    KeepsSpan s (schnorr e s ord dst) := by
  intro t got
  simp only [schnorr, ResidentSchnorr.call, Option.map_eq_some_iff, bind, pure, Option.bind_eq_some_iff,
    Option.some.injEq, Prod.exists, Prod.mk.injEq] at got
  grind [many_span]

theorem load_span (e : Env σ) (s : State σ) : KeepsSpan s (load e s) := by
  intro t got
  simp only [load, Option.map_eq_some_iff, Prod.exists] at got
  obtain ⟨r,w,arg,got,rfl⟩ := got
  unfold CurveLoad.raw at got
  simp only [bind, Option.bind_eq_some_iff, Prod.exists] at got
  obtain ⟨width, start, read, got⟩ := got
  have same := Literal.byteSpan read
  split at got
  · simp only [Option.bind_eq_some_iff, Prod.exists] at got
    grind [Literal.compactSpan]
  · simp only [Option.bind_eq_some_iff, Prod.exists] at got
    obtain ⟨_, _, fields, after, payload, _, _, ok, paid, _, got⟩ := got
    cases ok <;> simp_all [Option.bind_eq_some_iff]
    grind [Literal.payloadSpan]

end RegScript.CSource.CurveExec
