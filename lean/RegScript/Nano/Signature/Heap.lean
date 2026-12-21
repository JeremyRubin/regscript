import RegScript.Nano.Signature.Dispatch
import RegScript.Nano.Circuit.Product

namespace RegScript.NanoBase.SignatureHeap
open TransactionFields SignatureTemplate SignatureFrame SignatureDispatch

private def geometry (s : Shape) (ann : Option Nat) : Ports s ann (total s*8+1) :=
  let zero := fun _ : Fin 8 => (Product.right (total s*8) 1).pin 0
  ⟨Product.left (total s*8) 1,fun _ => zero,fun _ => zero,fun _ => zero⟩

private theorem part_width (p : Ports s ann n) (q : Ports s ann m) (k : Part s) :
    (part p k).length=(part q k).length := by cases k <;> simp [part]

private theorem lanes_width (p : Ports s ann n) (q : Ports s ann m) (v : Form s) :
    (lanes (part p) v).length=(lanes (part q) v).length := by
  induction v with
  | field k => exact part_width p q k
  | literal _ => rfl
  | append x y hx hy => simp [lanes,hx,hy]
  | hash v h => exact h

private theorem expr_width (p : Ports s ann n) (q : Ports s ann m) (v : Form s) :
    expr p v = expr q v := by
  unfold expr
  dsimp only
  rw [lanes_width p q,funext (part_width p q)]

private def largest : (n : Nat) → (Fin n → Nat) → Nat
  | 0,_ => 0
  | k+1,f => max (f 0) (largest k (fun i => f i.succ))

private theorem fits (f : Fin n → Nat) (i : Fin n) : f i≤largest n f := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih (fun j => f j.succ) j) (Nat.le_max_right ..)

private def cost (s : Shape) (ann : Option Nat) (i : Fin s.inputs.length) (t : UInt8) :=
  ((make s i ann t).map (fun v => (Circuit.wordProgram (expr (geometry s ann) v)).size)).getD 0

/-- The seven supported modes and all candidate input indices reuse one
heap. The bound depends exclusively on transaction and annex geometry. -/
def width (s : Shape) (ann : Option Nat) := largest s.inputs.length fun i => largest 256 fun t => cost s ann i t.val.toUInt8

def area (p : Ports s ann n) (heap : Layout (width s ann) m) : Scratch p m := fun i t v made =>
  heap.inside (Layout.slice 0 (by
    have byte : t.toNat.toUInt8=t := UInt8.toNat_inj.mp (Nat.mod_eq_of_lt t.toNat_lt)
    have outer := fits (fun i : Fin s.inputs.length => largest 256 fun k => cost s ann i k.val.toUInt8) i
    have inner := fits (fun k : Fin 256 => cost s ann i k.val.toUInt8) ⟨t.toNat,t.toNat_lt⟩
    have bound : cost s ann i t≤width s ann := by rw [←byte]; exact Nat.le_trans inner outer
    rw [cost,made,Option.map_some,Option.getD_some,←expr_width p (geometry s ann)] at bound
    exact Nat.zero_add _ ▸ bound))

end RegScript.NanoBase.SignatureHeap
