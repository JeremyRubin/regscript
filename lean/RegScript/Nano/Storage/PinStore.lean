import RegScript.Nano.Base
import RegScript.BoundedFold

namespace RegScript.NanoBase

/-- A terminal node supplies all bits in its interval on demand. Branches
partition at the next address bit. A replacement can discard a whole subtree
without reading any of the scratch pins it contained. -/
private inductive PinTree (n : Nat) : Nat → Nat → Type where
  | leaf {base d} (value : Frame n) : PinTree n base d
  | fork {base d} (mid : Nat) (atMid : mid=base+2^d)
      (left : PinTree n base d) (right : PinTree n mid d) : PinTree n base (d+1)

private def PinTree.get (i : Fin n) (s : @& PinTree n base d) : Bool :=
  match s with
  | .leaf v => v i
  | .fork mid _ l r => if i.val<mid then l.get i else r.get i

private def PinTree.children : PinTree n base (d+1) → PinTree n base d × PinTree n (base+2^d) d
  | .leaf v => (.leaf v, .leaf v)
  | .fork _ rfl l r => (l,r)

private theorem PinTree.get_children (s : PinTree n base (d+1)) (i : Fin n) :
    s.get i = if i.val<base+2^d then s.children.1.get i else s.children.2.get i := by
  cases s with
  | leaf => simp [children,get]
  | fork mid eq l r => subst mid; rfl

private def PinTree.replace (lo stop : Nat) (v : Frame n) (base d : Nat) (s : PinTree n base d) : PinTree n base d :=
  if stop≤base ∨ base+2^d≤lo then s
  else if lo≤base ∧ base+2^d≤stop then .leaf v
  else match d with
  | 0 => s
  | k+1 =>
    let (l,r) := s.children
    .fork (base+2^k) rfl (l.replace lo stop v base k) (r.replace lo stop v (base+2^k) k)

private theorem PinTree.get_replace (lo stop : Nat) (v : Frame n) (d base : Nat)
    (s : PinTree n base d) (i : Fin n) (lower : base≤i.val) (upper : i.val<base+2^d) :
    (s.replace lo stop v base d).get i =
      if lo≤i.val ∧ i.val<stop then v i else s.get i := by
  induction d generalizing base with
  | zero =>
    simp only [replace,Nat.pow_zero] at *
    split
    · rw [if_neg (by omega)]
    · split
      · rw [if_pos (by omega)];rfl
      · omega
  | succ d ih =>
    rw [replace]
    split
    · rw [if_neg (by omega)]
    · split
      · rw [if_pos (by omega)];rfl
      · rw [get_children s]
        simp only [get]
        rw [Nat.pow_succ] at upper
        split
        · rw [ih] <;> omega
        · rw [ih] <;> omega

structure PinStore (n : Nat) where private mk ::
  private tree : PinTree n 0 (n.log2+1)

namespace PinStore

def ofFrame (f : Frame n) : PinStore n := ⟨.leaf f⟩

def read (s : PinStore n) (i : Fin n) := s.tree.get i

@[simp] theorem read_ofFrame (f : Frame n) : (ofFrame f).read = f := rfl

def writeRange (s : PinStore n) (start len : Nat) (value : Frame n) : PinStore n :=
  ⟨s.tree.replace start (start+len) value 0 _⟩

theorem writeRange_eq (s : PinStore n) (start len : Nat) (value : Frame n) (i : Fin n) :
    (s.writeRange start len value).read i =
      if start≤i.val ∧ i.val<start+len then value i else s.read i :=
  PinTree.get_replace _ _ _ _ _ _ _ (Nat.zero_le _) (by simpa using Nat.lt_trans i.isLt (Nat.lt_log2_self (n:=n)))

def writeBit (s : PinStore n) (i : Fin n) (b : Bool) := s.writeRange i.val 1 (fun _ => b)

theorem writeBit_eq (s : PinStore n) (i : Fin n) (b : Bool) :
    (s.writeBit i b).read = fun j => if j=i then b else s.read j := by
  funext j
  simp only [writeBit,writeRange_eq]
  congr 1
  apply propext
  rw [Fin.ext_iff]
  omega

end PinStore
end RegScript.NanoBase
