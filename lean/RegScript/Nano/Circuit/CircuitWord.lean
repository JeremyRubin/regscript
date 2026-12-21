import RegScript.Nano.Circuit.Circuit

namespace RegScript.NanoBase.Circuit
open Std.Sat Std.Tactic.BVDecide

structure WordProgram (w : Nat) where
  size : Nat
  body : Body size
  atom : Fin size → Option BVBit
  output : Fin w → Fin size

def WordProgram.input (p : WordProgram w) (a : BVExpr.Assignment) : Frame p.size :=
  fun j => (p.atom j).elim false a.toAIGAssignment

def WordProgram.read (p : WordProgram w) (f : Frame p.size) : BitVec w :=
  (BitVec.ofBoolListLE (List.ofFn fun i => f (p.output i))).cast (by simp)

theorem read_bit (p : WordProgram w) (f : Frame p.size) (i : Fin w) :
    (p.read f).getLsbD i.val = f (p.output i) := by
  simp only [WordProgram.read, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD]
  simp [i.isLt]

/-- All result bits share one graph and run. Only atom pins receive
input data; each output pin indexes a previously computed gate. -/
def wordProgram (e : BVExpr w) : WordProgram w :=
  let v := (BVExpr.bitblast AIG.empty ⟨e, .empty⟩).result.val
  ⟨_, compile v.aig, atomAt v.aig,
    fun i => result v.aig (v.vec.get i.val i.isLt)⟩

theorem wordProgram_eq (e : BVExpr w) (a : BVExpr.Assignment) :
    let p := wordProgram e
    (run p.body (p.input a)).map p.read = some (e.eval a) := by
  let v := (BVExpr.bitblast AIG.empty ⟨e, .empty⟩).result.val
  have h (i : Fin w) := compile_eq v.aig (v.vec.get i.val i.isLt) a.toAIGAssignment
  have sem (i : Fin w) := BVExpr.denote_bitblast AIG.empty ⟨e, .empty⟩ a
    (BVExpr.Cache.Inv_empty _) i.val i.isLt
  dsimp only
  cases hf : run (wordProgram e).body ((wordProgram e).input a) with
  | none =>
    change run (compile v.aig) (inputs v.aig a.toAIGAssignment) = none at hf
    simpa [hf] using compile_succeeds v.aig a.toAIGAssignment
  | some f =>
    simp only [Option.map_some, Option.some.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [read_bit _ _ ⟨i,hi⟩]
    change run (compile v.aig) (inputs v.aig a.toAIGAssignment) = some f at hf
    have bit := h ⟨i,hi⟩
    rw [hf] at bit
    exact (Option.some.inj bit).trans (sem ⟨i,hi⟩)

def WordProgram.compute (p : WordProgram w) (a : BVExpr.Assignment) : BitVec w :=
  ((runVector p.body (Vector.ofFn (p.input a))).map (fun v => p.read (readVector v))).getD 0

theorem compute_eq (e : BVExpr w) (a : BVExpr.Assignment) :
    (wordProgram e).compute a = e.eval a := by
  have h := wordProgram_eq e a
  dsimp only at h
  rw [← show readVector (Vector.ofFn ((wordProgram e).input a)) = (wordProgram e).input a by
    funext i; simp [readVector], ← runVector_eq] at h
  simpa [WordProgram.compute, Option.map_map, Function.comp_def] using
    congrArg (fun x => x.getD 0) h

end RegScript.NanoBase.Circuit
