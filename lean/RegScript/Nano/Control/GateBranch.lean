import RegScript.Nano.Circuit.Circuit
import RegScript.Nano.Circuit.Wiring

namespace RegScript.NanoBase.GateBranch
open Std.Sat Std.Tactic.BVDecide

private def choose (src : Source m) (yes no : Body m) : Body m :=
  match src with
  | .literal b => if b then yes else no
  | .pin i => .branch i yes no

private theorem choose_eq (src : Source m) (yes no : Body m) (f : Frame m) :
    run (choose src yes no) f=if src.read f then run yes f else run no f := by
  cases src with
  | literal b => cases b <;> rfl
  | pin i => cases h : f i <;> simp [choose,run,Source.read,h]

/-- Inline a gate into its success and failure continuations. Only input
atoms inspect caller pins; edge inversions exchange the continuations.
No gate workspace is reserved in the persistent caller layout. -/
private def gate [DecidableEq α] [Hashable α] (g : AIG α) (wire : α → Source m) :
    Nat → Fin g.decls.size → Bool → Body m → Body m → Body m
  | 0,_,_,_,_ => .reject
  | fuel+1,i,inv,hit,miss =>
    let yes := if inv then miss else hit
    let no := if inv then hit else miss
    match h : g.decls[i] with
    | .false => no
    | .atom a => choose (wire a) yes no
    | .gate l r =>
      have order := g.hdag i.isLt h
      gate g wire fuel ⟨l.gate,by omega⟩ l.invert
        (gate g wire fuel ⟨r.gate,by omega⟩ r.invert yes no) no

private theorem gate_eq [DecidableEq α] [Hashable α] (g : AIG α) (wire : α → Source m) (fuel : Nat)
    (i : Fin g.decls.size) (inv : Bool) (yes no : Body m) (f : Frame m) (room : i.val<fuel) :
    run (gate g wire fuel i inv yes no) f =
      if AIG.denote (fun a => (wire a).read f) ⟨g,⟨i.val,inv,i.isLt⟩⟩ then run yes f else run no f := by
  induction fuel generalizing i inv yes no with
  | zero => omega
  | succ k ih =>
    rw [gate]
    split
    · rename_i h
      rw [AIG.denote_idx_false h];cases inv <;> rfl
    · rename_i a h
      rw [choose_eq,AIG.denote_idx_atom h]
      cases (wire a).read f <;> cases inv <;> rfl
    · rename_i l r h
      have order := g.hdag i.isLt h
      rw [ih _ _ _ _ (show l.gate<k by omega),ih _ _ _ _ (show r.gate<k by omega),AIG.denote_idx_gate h]
      cases AIG.denote (fun a => (wire a).read f) ⟨g,⟨l.gate,l.invert,by omega⟩⟩ <;>
        cases AIG.denote (fun a => (wire a).read f) ⟨g,⟨r.gate,r.invert,by omega⟩⟩ <;>
        cases inv <;> rfl

def body (e : BVLogicalExpr) (wire : BVBit → Source m) (yes no : Body m) : Body m :=
  let p := e.bitblast
  gate p.aig wire p.aig.decls.size ⟨p.ref.gate,p.ref.hgate⟩ p.ref.invert yes no

theorem body_eq (e : BVLogicalExpr) (wire : BVBit → Source m) (yes no : Body m) (f : Frame m)
    (a : BVExpr.Assignment) (encoded : ∀ b, (wire b).read f=a.toAIGAssignment b) :
    run (body e wire yes no) f=if e.eval a then run yes f else run no f := by
  rw [body,gate_eq _ _ _ _ _ _ _ _ (by exact e.bitblast.ref.hgate),funext encoded]
  rw [←BVLogicalExpr.denote_bitblast]

end RegScript.NanoBase.GateBranch
