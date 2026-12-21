import RegScript.Nano.Receipt.FinalReceipt

namespace RegScript.NanoBase.FinalReceipt
open CandidateProbe PooledEntry

abbrev Size (n : Nat) := n+count+161
def input (n : Nat) : Layout n (Size n) := Layout.slice 0 (by unfold Size; omega)
private def scratch (n : Nat) : Layout count (Size n) := Layout.slice n (by unfold Size; omega)
def result (n : Nat) : Layout 161 (Size n) := Layout.slice (n+count) (by unfold Size; omega)

/-- Run a physical verifier and publish its receipt onto an independent
output span. The verifier can reject at any depth. -/
def close (program : Body n) (p : Ports n) : Body (Size n) :=
  (input n).link program |>.seq (body p (input n) (scratch n) (result n))

def observe (f : Option (Frame (Size n))) : Observation :=
  (f.map (fun g => decode (bits ((result n).get g)))).getD CSource.ReleasePublic.zero

private theorem publish (program : Body n) (src : Layout n m) (terminal : Body m)
    (read : Frame m → Observation) (answer : Frame n → Observation)
    (sound : ∀ f, ∃ g, run terminal f = some g ∧ read g = answer (src.get f))
    (f : Frame m) :
    (((run ((src.link program).seq terminal) f).map read).getD CSource.ReleasePublic.zero) =
      ((run program (src.get f)).map answer).getD CSource.ReleasePublic.zero := by
  rw [run,Layout.link_eq]
  cases step : run program (src.get f) with
  | none => rfl
  | some u =>
    obtain ⟨g,done_,value⟩ := sound (src.put f u)
    simp only [Option.map_some,Option.bind_some,done_,Option.getD_some,value,Layout.get_put]

theorem close_eq (program : Body n) (p : Ports n) (f : Frame (Size n)) :
    observe (run (close program p) f) =
      ((run program ((input n).get f)).map (fun g =>
        observation (bits (fun i => g (p.entry i))) (bits (fun i => g (p.counters i))) (g p.overflow))).getD
        CSource.ReleasePublic.zero := by
  refine publish program (input n) (body p (input n) (scratch n) (result n))
    (fun g => decode (bits ((result n).get g)))
    (fun g => observation (bits (fun i => g (p.entry i))) (bits (fun i => g (p.counters i))) (g p.overflow)) ?_ f
  intro st
  have apart (i : Fin n) : (scratch n).localPin ((input n).pin i)=none := by
    have := i.isLt; simp [scratch,input,Layout.slice]; omega
  have off (i : Fin count) : (result n).localPin ((scratch n).pin i)=none := by
    simp [result,scratch,Layout.slice]
  obtain ⟨g,done_,value,_⟩ := body_eq p (input n) (scratch n) (result n) st apart off
  exact ⟨g,done_,value⟩

end RegScript.NanoBase.FinalReceipt
