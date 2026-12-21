import RegScript.Nano.Circuit.CircuitWord
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.Circuit
open Std.Tactic.BVDecide

/-- The caller's data, scratch and destination all live in one physical
frame. The output may overwrite the input. Code sees only pin numbers. -/
def WordProgram.call (p : WordProgram w) (args : Layout a n) (scratch : Layout p.size n)
    (out : Layout w n) (wire : BVBit → Source a) : Body n :=
  .seq (args.load scratch (fun j => (p.atom j).elim (.literal false) wire) (List.finRange p.size))
    (.seq (scratch.link p.body) (scratch.load out (fun i => .pin (p.output i)) (List.finRange w)))

/-- Every output pin receives its specified bit. Every caller pin outside
the output and scratch retains its previous value. Incoming scratch can
contain any values, including the result of a previous call. -/
theorem call_eq (e : BVExpr w) (args : Layout a n) (scratch : Layout (wordProgram e).size n)
    (out : Layout w n) (wire : BVBit → Source a) (f : Frame n) (assign : BVExpr.Assignment)
    (apart : ∀ i, scratch.localPin (args.pin i) = none)
    (offOut : ∀ i, out.localPin (scratch.pin i) = none)
    (encoded : ∀ atom, (wire atom).read (args.get f) = assign.toAIGAssignment atom) :
    ∃ f', run ((wordProgram e).call args scratch out wire) f = some f' ∧
      (∀ i, out.get f' i = (e.eval assign).getLsbD i.val) ∧
      ∀ j, out.localPin j = none → scratch.localPin j = none → f' j = f j := by
  let p := wordProgram e
  have init : (fun i => ((p.atom i).elim (.literal false) wire).read (args.get f)) = p.input assign := by
    funext i
    cases h : p.atom i with
    | none => simp [WordProgram.input, h, Source.read]
    | some bit => simpa only [WordProgram.input, h, Option.elim_some] using encoded bit
  have h := wordProgram_eq e assign
  change (run p.body (p.input assign)).map p.read = some (e.eval assign) at h
  cases hs : run p.body (p.input assign) with
  | none => simp [hs] at h
  | some s =>
    have val : p.read s = e.eval assign := by simpa [hs] using h
    refine ⟨out.put (scratch.put f s) (fun i => s (p.output i)), ?_, ?_, ?_⟩
    · change run (p.call args scratch out wire) f = _
      unfold WordProgram.call
      rw [run, Layout.load_all args scratch apart, init, Option.bind_some, run,
        ← Layout.link_put, hs, Option.map_some, Option.bind_some, Layout.load_all scratch out offOut,
        Layout.get_put]
      rfl
    · intro i
      rw [Layout.get_put, ← val, read_bit]
    · intro j ho hw
      simp [Layout.put, ho, hw]

end RegScript.NanoBase.Circuit
