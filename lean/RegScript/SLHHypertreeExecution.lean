import RegScript.SLHXmss
import RegScript.SLHWots

namespace RegScript.SLH
open VM Wire SLH128s

private theorem layer_exec (ctx : Context) (wots : WotsPrefix ctx) (frame : ExecFrame) (i tree leaf : Nat)
    (pad root sig node : Bytes) (s t : Machine)
    (layerBound : i < 7) (treeBound : tree < 2^54) (leafBound : leaf < 512)
    (padWidth : pad.length = 64) (sigWidth : sig.length = 7856) (nodeWidth : node.length = 16)
    (state : LayerState pad root sig (183+i*44) tree leaf node s)
    (run : execCode {ctx with sha256 := Hash.sha256} (frame.enter i) layerBody s = some t) :
    LayerState pad root sig (183+(i+1)*44) (tree/512) (tree%512) (xmssRoot pad node sig i tree leaf) t := by
  have parts : layerBody = layerBody.take 7 ++ layerBody.drop 7 := (List.take_append_drop ..).symm
  rw [parts, execCode_append] at run
  obtain ⟨mid, first, last⟩ := Option.bind_eq_some_iff.mp run
  exact xmss_suffix ctx frame i tree leaf pad root sig node mid t layerBound treeBound leafBound
    padWidth sigWidth (wots frame i tree leaf pad root sig node s mid layerBound treeBound leafBound
      padWidth sigWidth nodeWidth state first) last

private theorem layers_exec (ctx : Context) (wots : WotsPrefix ctx) (frame : ExecFrame)
    (pad root sig : Bytes) (padWidth : pad.length = 64) (sigWidth : sig.length = 7856)
    (n i tree leaf : Nat) (node : Bytes) (s t : Machine) (layerBound : i+n ≤ 7)
    (treeBound : tree < 2^54) (leafBound : leaf < 512) (nodeWidth : node.length = 16)
    (state : LayerState pad root sig (183+i*44) tree leaf node s)
    (run : (List.range' i n).foldlM (fun st j =>
      execCode {ctx with sha256 := Hash.sha256} (frame.enter j) layerBody st) s = some t) :
    t.registers 5 = root ∧ t.registers 13 = hypertreeLayers pad sig i n node tree leaf := by
  induction n generalizing i tree leaf node s with
  | zero => cases run; exact ⟨state.root, state.node⟩
  | succ n ih =>
    simp only [List.range'_succ, List.foldlM_cons, bind, Option.bind_eq_some_iff] at run
    obtain ⟨mid, step, later⟩ := run
    have next := layer_exec ctx wots frame i tree leaf pad root sig node s mid (by omega)
      treeBound leafBound padWidth sigWidth nodeWidth state step
    apply ih (i+1) (tree/512) (tree%512) _ mid (by omega) (by omega) (by omega) _ next later
    exact pathFrom_length _ _ _ _ _ (hash16_length _)

/-- Seven successful executions of the wire layer recover the independent
hypertree root and preserve the committed public root for the final COMPARE. -/
theorem hypertree_exec (ctx : Context) (frame : ExecFrame)
    (pad root sig node : Bytes) (tree leaf : Nat) (s t : Machine)
    (padWidth : pad.length = 64) (sigWidth : sig.length = 7856) (nodeWidth : node.length = 16)
    (treeBound : tree < 2^54) (leafBound : leaf < 512)
    (state : LayerState pad root sig 183 tree leaf node s)
    (run : execInstr {ctx with sha256 := Hash.sha256} frame (.loop 6 77 layerBody) s = some t) :
    t.registers 5 = root ∧ t.registers 13 = hypertreeRoot pad node sig tree leaf := by
  simp only [execInstr, bind, Option.bind_eq_some_iff, repeatBody, List.range_eq_range'] at run
  obtain ⟨paid, charge, _, _, start, charge', steps⟩ := run
  have debit {a b : Machine} {v : Nat} (h : a.debit v = some b) : b = {a with work := a.work - v} := by
    unfold Machine.debit at h
    split at h <;> cases h
    rfl
  rw [debit charge'] at steps
  rw [debit charge] at steps
  apply layers_exec ctx (wots_prefix ctx) frame pad root sig padWidth sigWidth 7 0 tree leaf node _ t
    (by decide) treeBound leafBound nodeWidth _ steps
  exact ⟨state.pad, state.root, state.tree, state.leaf, state.node, state.stack, state.alt, state.stream⟩

end RegScript.SLH
