import RegScript.Nano.Storage.StoreFrame
import RegScript.Nano.Directory.Compare
import RegScript.Nano.Program.PortProgram
import RegScript.Nano.Curve.Field
import RegScript.Nano.Curve.Root

namespace RegScript.NanoBase.FreshBank
open Std.Tactic.BVDecide CandidateProbe OperandFrame

structure Ports (n : Nat) where
  count : Fin 32 → Fin n
  capacity : Fin 64 → Fin 32 → Fin n
  width : Fin 64 → Fin 32 → Fin n
  stride : Fin 64 → Fin 32 → Fin n

private def sources (p : Ports n) (i : Fin 64) : Lean.RArray (PortProgram.Port n) :=
  .branch 2 (.branch 1 (.leaf ⟨32,p.capacity i⟩) (.leaf ⟨32,p.width i⟩)) (.leaf ⟨32,p.stride i⟩)

private def expression : BVExpr 140 :=
  let cap : BVExpr 32 := .var 0
  let width : BVExpr 32 := .var 1
  let stride : BVExpr 32 := .var 2
  let plain : BVExpr 32 := .append (.const 0#22) (.extract 0 10 width) rfl
  let used := CurveRoot.pick (.extract 10 1 width) cap (.const 0#32)
  let variableWidth := Field.nonzero (.bin plain .xor stride)
  .append (.append (.const 0#32) cap rfl) (.append (.append (.const 0#32) used rfl)
    (.append (.extract 0 10 width) (.append variableWidth (.const 1#1) rfl) rfl) rfl) rfl

def count := (Circuit.wordProgram expression).size

def config (cap width stride : BitVec 32) : BitVec 140 :=
  let plain := (0#22 ++ width.extractLsb' 0 10)
  let used := if width.getLsbD 10 then cap else 0
  (0#32 ++ cap) ++ ((0#32 ++ used) ++ (width.extractLsb' 0 10 ++ (BitVec.ofBool (plain != stride) ++ 1#1)))

private theorem variable_eq (x y : BVExpr 32) (a : BVExpr.Assignment) :
    (Field.nonzero (.bin x .xor y)).eval a = BitVec.ofBool (x.eval a != y.eval a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have z : j=0 := by omega
  subst j
  rw [Field.nonzero_eq,BitVec.getLsbD_ofBool]
  simp only [Field.nat,BVExpr.eval_bin,BVBinOp.eval_xor]
  have word (u v : BitVec 32) : decide ((u ^^^ v).toNat ≠ 0) = (u != v) := by
    have h : (u ^^^ v).toNat = 0 ↔ u=v := by
      change (u ^^^ v).toNat = (0#32).toNat ↔ _
      rw [BitVec.toNat_inj,BitVec.xor_eq_zero_iff]
    by_cases same : u=v <;> simp_all
  exact word _ _

private theorem expr_eq (p : Ports n) (i : Fin 64) (f : Frame n) :
    expression.eval (PortProgram.assign f (sources p i)) =
      config (PinnedWord.value (p.capacity i) f) (PinnedWord.value (p.width i) f) (PinnedWord.value (p.stride i) f) := by
  simp only [expression,BVExpr.eval_append,BVExpr.eval_extract,BVExpr.eval_const,variable_eq]
  simp only [CurveRoot.pick_eq,BVExpr.eval_extract,BVExpr.eval_var,BVExpr.eval_const,config]
  congr 2
  congr 2
  congr 1
  change ((PinnedWord.value (p.width i) f).extractLsb' 10 1).getLsbD 0=_
  simp

private def build (p : Ports n) (i : Fin 64) (src : Layout n frame) (scratch : Layout count frame) (out : Layout 140 frame) :=
  (Circuit.wordProgram expression).call src scratch out (PortProgram.wire (sources p i))

/-- If there are no descriptors the first bank is the implicit
1,000-cell queue. All other undeclared rows remain empty. -/
def active (p : Ports n) (f : Frame n) := max 1 (PinnedWord.value p.count f).toNat
def capacity (p : Ports n) (f : Frame n) (i : Fin 64) :=
  if (PinnedWord.value p.count f).toNat = 0 then 1000#32 else PinnedWord.value (p.capacity i) f
def width (p : Ports n) (f : Frame n) (i : Fin 64) :=
  if (PinnedWord.value p.count f).toNat = 0 then 520#32 else PinnedWord.value (p.width i) f
def stride (p : Ports n) (f : Frame n) (i : Fin 64) :=
  if (PinnedWord.value p.count f).toNat = 0 then 522#32 else PinnedWord.value (p.stride i) f

private def unused (i : Fin 64) : BitVec 140 :=
  if i.val = 0 then config 1000 520 522 else 0

def body (p : Ports n) (i : Fin 64) (src : Layout n frame) (scratch : Layout count frame) (out : Layout 140 frame) :=
  DirectoryCode.greater (src.pin ∘ p.count) i.val (build p i src scratch out)
    (out.link (Product.constant (fun j => (unused i).getLsbD j.val))) 32 (Nat.le_refl _)

def expected (p : Ports n) (i : Fin 64) (f : Frame n) : BitVec 140 :=
  if i.val < active p f then config (capacity p f i) (width p f i) (stride p f i) else 0

theorem body_eq (p : Ports n) (i : Fin 64) (src : Layout n frame) (scratch : Layout count frame) (out : Layout 140 frame)
    (f : Frame frame) (away : ∀ j, scratch.localPin (src.pin j)=none)
    (off : ∀ j, out.localPin (scratch.pin j)=none) :
    ∃ g, run (body p i src scratch out) f=some g ∧
      bits (out.get g)=expected p i (src.get f) ∧
      ∀ j, out.localPin j=none → scratch.localPin j=none → g j=f j := by
  have fit : i.val<2^32 := by have := i.isLt; omega
  rw [body,DirectoryCode.greater_word _ _ fit]
  change ∃ g, (if i.val < (PinnedWord.value p.count (src.get f)).toNat then _ else _) = some g ∧ _
  by_cases live : i.val < (PinnedWord.value p.count (src.get f)).toNat
  · rw [if_pos live]
    let a := PortProgram.assign (src.get f) (sources p i)
    obtain ⟨g,ran,output,rest⟩ := Circuit.call_eq expression src scratch out (PortProgram.wire (sources p i)) f a
      away off (PortProgram.wire_eq _ _)
    refine ⟨g,ran,?_,rest⟩
    have word : bits (out.get g) = expression.eval a := BitVec.eq_of_getLsbD_eq fun j hj =>
      (bits_at _ ⟨j,hj⟩).trans (output ⟨j,hj⟩)
    have pos : (PinnedWord.value p.count (src.get f)).toNat ≠ 0 := by omega
    have present : i.val < active p (src.get f) := Nat.lt_of_lt_of_le live (Nat.le_max_right _ _)
    rw [expected,if_pos present,word,expr_eq]
    simp only [capacity,width,stride,pos,if_false]
  · rw [if_neg live,Layout.link_eq,Product.constant_eq]
    refine ⟨_,rfl,?_,?_⟩
    · rw [Layout.get_put]
      have eq : unused i = expected p i (src.get f) := by
        by_cases zero : i.val=0
        · have empty : (PinnedWord.value p.count (src.get f)).toNat = 0 := by omega
          simp [unused,expected,active,capacity,width,stride,empty,zero]
        · have past : ¬i.val < active p (src.get f) := by unfold active; omega
          simp [unused,expected,past,zero]
      rw [←eq]
      exact BitVec.eq_of_getLsbD_eq fun j hj => bits_at _ ⟨j,hj⟩
    · intro j hj _; simp [Layout.put,hj]

end RegScript.NanoBase.FreshBank
