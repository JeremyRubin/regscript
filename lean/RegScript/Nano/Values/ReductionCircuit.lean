import RegScript.Nano.Values.ReductionStep
import RegScript.Nano.Batch.Age
import RegScript.Nano.Storage.StoreEmbedding
import RegScript.Nano.Walk.Equal

namespace RegScript.NanoBase.WalkReduction
open CandidateProbe OperandFrame Std.Tactic.BVDecide ReleaseReduction

/-- Each update reads the low 32-bit accumulator and two byte lanes.
All modes reuse one scratch region. -/
def expression (mode : Mode) : BVExpr 32 :=
  let p : BVExpr 48 := .var 0
  ReductionStep.update mode (.extract 0 32 p) (.extract 32 8 p) (.extract 40 8 p)

private abbrev gateCount (mode : Mode) := (Circuit.wordProgram (expression mode)).size

private opaque capacity : {n : Nat // ∀ mode, gateCount mode ≤ n} := by
  let modes := [Mode.l1,.l0,.l2sq,.linf,.dot,.hamming]
  refine ⟨modes.foldr (fun m n => max (gateCount m) n) 0,?_⟩
  intro mode
  have member : mode ∈ modes := by cases mode <;> simp [modes]
  generalize modes = ms at *
  induction ms with
  | nil => contradiction
  | cons m tail ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp member with rfl | rest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih rest) (Nat.le_max_right _ _)

abbrev width := 48 + capacity.val
def packet (w : Layout width m) := w.inside (Product.left 48 capacity.val)
def gates (w : Layout width m) (mode : Mode) :=
  w.inside (Layout.slice 48 (Nat.add_le_add_left (capacity.property mode) _) : Layout (gateCount mode) width)
def sum (w : Layout width m) := (packet w).inside (Layout.slice 0 (by decide) : Layout 32 48)
def lane (w : Layout width m) (right : Bool) :=
  (packet w).inside (Layout.slice (if right then 40 else 32) (by cases right <;> decide) : Layout 8 48)

def update (w : Layout width m) (mode : Mode) :=
  PinnedWord.body id (expression mode) (packet w) (gates w mode) (sum w)

private theorem packetSlice (p : Layout n m) (f : Frame m) (off k : Nat) (room : off+k≤n) :
    (bits (p.get f)).extractLsb' off k=bits ((p.inside (Layout.slice off room : Layout k n)).get f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',show decide (i<k)=true from decide_eq_true hi,Bool.true_and,
    bits_at _ (⟨i,hi⟩ : Fin k),bits_at _ (⟨off+i,by omega⟩ : Fin n)];rfl

theorem update_eq (w : Layout width m) (mode : Mode) (f : Frame m) (acc : Nat) (x y : UInt8)
    (prev : (bits ((sum w).get f)).toNat = acc)
    (lhs : bits ((lane w false).get f) = x.toBitVec)
    (rhs : bits ((lane w true).get f) = y.toBitVec)
    (room : step mode acc (x,y) < 2^32) :
    ∃ g, run (update w mode) f = some g ∧
      (bits ((sum w).get g)).toNat = step mode acc (x,y) ∧
      ∀ j, w.localPin j = none → g j = f j := by
  have sep : before (packet w) (gates w mode) :=
    embedding_before w _ _ (by intro j; simp [Product.left,Layout.slice,Nat.not_le_of_gt j.isLt])
  have free : before (gates w mode) (sum w) := outside_embedding _ _ _ (before_symm _ _ sep)
  obtain ⟨g,ran,out,keep⟩ := PinnedWord.body_eq id (expression mode) (packet w) (gates w mode) (sum w) f sep free
  refine ⟨g,ran,?_,?_⟩
  · let p : BVExpr 48 := .var 0
    let a : BVExpr.Assignment := .leaf ⟨bits ((packet w).get f)⟩
    have slice (off k : Nat) (room : off+k≤48) :
        (p.extract off k).eval a = bits (((packet w).inside (Layout.slice off room : Layout k 48)).get f) :=
      packetSlice (packet w) f off k room
    have start : ((p.extract 0 32).eval a).toNat = acc := by rw [slice _ _ (by decide)];exact prev
    change bits ((sum w).get g)=(expression mode).eval a at out
    rw [out]
    exact (ReductionStep.update_eq mode (p.extract 0 32) (p.extract 32 8) (p.extract 40 8) a x y
      ((slice 32 8 (by decide)).trans lhs) ((slice 40 8 (by decide)).trans rhs)
      (by rw [start];exact room)).trans (by rw [start])
  · intro j off
    apply keep <;> simp [sum,gates,packet,Layout.inside,off]

end RegScript.NanoBase.WalkReduction
