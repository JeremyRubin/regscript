import RegScript.RV.Copy.Region
import RegScript.RV.Emit.Image

/-! The emitter has two differently allocated copies of the same Huffman
loop. Check the decoded instructions and carry the surrounding machine's
continuations through the common loop proof. -/
namespace RegScript.RVEmitLiterals
open RV64

set_option maxRecDepth 8192

/-- The contiguous stream shares a single allocation. In the paged
stream x6 and x7 swap roles just after the final Huffman group. -/
inductive Site where
  | contiguous | paged | trailer
  deriving DecidableEq

namespace Site

private def registers : Site → List Nat
  | .contiguous =>
    [0,1,2,3,4,16,17,5,8,9,21,18,10,11,12,13,14,15,30,31,19,20,22,23,24,25,26,27,6,7,28,29]
  | .paged =>
    [0,1,2,3,4,13,14,15,11,9,8,18,10,23,24,25,27,12,7,28,29,30,22,21,31,20,26,19,16,17,5,6]
  | .trailer =>
    [0,1,2,3,4,13,15,14,11,9,8,18,10,23,24,25,27,12,7,28,29,30,22,21,31,20,26,19,16,17,5,6]

def reg (site : Site) (i : Nat) := ((registers site)[i]?).getD i

def inverse (site : Site) (i : Nat) :=
  if i < 32 then (registers site).idxOf i else i

private theorem bijection (p : Site) (i : Nat) :
    inverse p (reg p i) = i ∧ reg p (inverse p i) = i := by
  by_cases small : i < 32
  · have check : ∀ j : Fin 32,
        inverse p (reg p j.val) = j.val ∧ reg p (inverse p j.val) = j.val := by
      cases p <;> decide +kernel
    exact check ⟨i, small⟩
  · have len : (registers p).length = 32 := by cases p <;> rfl
    have same : reg p i = i := by rw [reg, List.getElem?_eq_none (by omega)]; rfl
    rw [same, inverse, if_neg small, same]
    exact ⟨rfl, rfl⟩

theorem inverse_reg (p : Site) (i : Nat) : inverse p (reg p i) = i :=
  (bijection p i).1

theorem reg_inverse (p : Site) (i : Nat) : reg p (inverse p i) = i :=
  (bijection p i).2

def project (site : Site) (s : Registers) : Registers := fun i => s (reg site i)
def restore (site : Site) (s : Registers) : Registers := fun i => s (inverse site i)

theorem restore_project (p : Site) (s : Registers) : restore p (project p s) = s := by
  funext i
  rw [restore, project, reg_inverse]

theorem project_restore (p : Site) (s : Registers) : project p (restore p s) = s := by
  funext i
  rw [project, restore, inverse_reg]

private theorem get_restore (p : Site) (s : Registers) (i : Nat) :
    get (restore p s) (reg p i) = get s i := by
  have zero : reg p i = 0 ↔ i = 0 := by
    have fixed : reg p 0 = 0 := by cases p <;> rfl
    constructor
    · intro h
      rw [← fixed] at h
      simpa only [inverse_reg] using congrArg (inverse p) h
    · exact fun h => h.symm ▸ fixed
  simp only [RV64.get, zero, restore, inverse_reg]

private theorem put_restore (p : Site) (s : Registers) (i v : Nat) :
    put (restore p s) (reg p i) v = restore p (put s i v) := by
  funext j
  have move : j = reg p i ↔ inverse p j = i :=
    ⟨fun h => h.symm ▸ inverse_reg p i, fun h => h ▸ (reg_inverse p j).symm⟩
  simp only [put, restore, move]

/-- The exceptional latch targets have a different displacement than
the loop bodies. Both copies branch to the same failure handler. -/
def place (p : Site) (pc : Nat) :=
  if pc = 153 then 347
  else if p = .contiguous then pc + (if pc = 51 ∨ pc = 52 then 193 else 194)
  else pc + (if pc = 51 ∨ pc = 52 then 44 else 43)

private def first : Site → Nat
  | .contiguous => 55
  | .paged => 69
  | .trailer => 141

private def stop : Site → Nat
  | .paged => 141
  | _ => 153

private theorem placed (p : Site) (pc : Nat) (lo : first p ≤ pc) (hi : pc < stop p) :
    place p pc = pc + (if p = .contiguous then 194 else 43) := by
  have bounds : 55 ≤ pc ∧ pc < 153 := by
    cases p <;> simp [first, stop] at * <;> omega
  have noLatch : ¬(pc = 51 ∨ pc = 52) := by omega
  rw [place, if_neg (by omega : pc ≠ 153), if_neg noLatch, if_neg noLatch]
  split <;> rfl

def groupExit (site : Site) (k pc : Nat) (s : Registers) :=
  execute rv code k (place site pc) (restore site s)

private def rename (p : Site) : Insn → Option Insn
  | .mk op d a b =>
    match op with
    | .jump => some (.mk op (place p d) 0 0)
    | .beq | .bne | .bltu | .bgeu => some (.mk op (place p d) (reg p a) (reg p b))
    | .sb | .sw | .ld | .lw | .lwu | .lbu | .lhu | .addi | .addiw | .slli | .srli | .srliw | .andi =>
      some (.mk op (reg p d) (reg p a) b)
    | .add | .subw | .addw | .sll | .srl | .or => some (.mk op (reg p d) (reg p a) (reg p b))
    | _ => none

private theorem checked (p : Site) :
    ((RVCopyLiterals.code.drop (first p)).take (stop p-first p)).map (rename p) =
      ((code.drop (place p (first p))).take (stop p-first p)).map some := by
  cases p <;> decide +kernel

private theorem rename_step (p : Site) (pc : Nat) (s : Registers) {x y : Insn}
    (next : Nat → Registers → Trace) (advance : place p (pc+1) = place p pc+1)
    (ok : rename p x = some y) :
    linkedStep rv RVCopyLiterals.code.length x pc s
      (fun q r => next (place p q) (restore p r)) =
    linkedStep rv code.length y (place p pc) (restore p s) next := by
  obtain ⟨op,d,a,b⟩ := x
  cases op <;> simp only [rename, reduceCtorEq, Option.some.injEq] at ok <;> try contradiction
  all_goals
    subst y
    simp only [linkedStep, step, get_restore, put_restore, advance]

private theorem fetch (p : Site) (pc : Nat) (inside : first p ≤ pc ∧ pc < stop p) :
    ∃ x y, RVCopyLiterals.code[pc]? = some x ∧ code[place p pc]? = some y ∧
      rename p x = some y := by
  have limit : stop p ≤ 153 := by cases p <;> decide
  have src := List.getElem?_eq_getElem
    (show pc < RVCopyLiterals.code.length by rw [RVCopyLiterals.code_length]; omega)
  have dst := List.getElem?_eq_getElem
    (show place p pc < code.length by
      rw [code_length, placed p pc inside.1 (by omega)]
      split <;> omega)
  refine ⟨_, _, src, dst, ?_⟩
  have index : place p (first p) + (pc-first p) = place p pc := by
    rw [placed p (first p) (by omega) (by omega), placed p pc inside.1 (by omega)]
    omega
  have nth := congrArg (fun xs : List (Option Insn) => xs[pc-first p]?) (checked p)
  simpa only [List.getElem?_map, List.getElem?_take,
    if_pos (by omega : pc-first p < stop p-first p), List.getElem?_drop, index,
    Nat.add_sub_of_le inside.1, src, dst, Option.map_some, Option.some.injEq] using nth

private theorem renamed_region (p : Site) {start endPC : Nat}
    (lo : first p ≤ start) (hi : endPC ≤ stop p) :
    RVCopyLiterals.runRegion start endPC rv (groupExit p) = groupExit p := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext pc s
    rw [RVCopyLiterals.runRegion, ih]
    split
    · -- The final jump does not fall through to word 153 in the paged copy.
      by_cases last : pc = 152
      · subst pc; cases p <;> rfl
      obtain ⟨x, y, src, dst, same⟩ := fetch p pc (by omega)
      have advance : place p (pc+1) = place p pc + 1 := by
        rw [placed p pc (by omega) (by omega)]
        have noLatch : ¬(pc+1 = 51 ∨ pc+1 = 52) := by
          cases p <;> simp [first, stop] at * <;> omega
        rw [place, if_neg (by omega : pc+1 ≠ 153), if_neg noLatch, if_neg noLatch]
        split <;> omega
      rw [src]
      conv => rhs; rw [groupExit, execute, dst]
      exact rename_step p pc s (execute rv code k) advance same
    · rfl

end Site

def groupSite (paged : Bool) : Site := if paged then .paged else .contiguous
def trailerSite (paged : Bool) : Site := if paged then .trailer else .contiguous

/-- Both inlined symbol loops agree with the linked emitter, including
all RAM operations and the two exit continuations. -/
theorem region_emit (paged : Bool) :
    RVCopyLiterals.region rv (Site.groupExit (groupSite paged)) =
      Site.groupExit (groupSite paged) :=
  Site.renamed_region (groupSite paged) (start := 69) (endPC := 141) (by cases paged <;> decide)
    (by cases paged <;> decide)

/-- The contiguous emitter also agrees on the stream header and trailer.
Words 51 and 52 exit to 244 and 245, while word 153 exits to 347. -/
theorem streamRegion_emit :
    RVCopyLiterals.streamRegion rv (Site.groupExit .contiguous) = Site.groupExit .contiguous :=
  Site.renamed_region .contiguous (start := 55) (endPC := 153) (by decide) (by decide)

/-- Both copies also share the twelve instructions of the trailer. -/
theorem trailerRegion_emit (p : Bool) :
    RVCopyLiterals.trailerRegion rv (Site.groupExit (trailerSite p)) =
      Site.groupExit (trailerSite p) :=
  Site.renamed_region (trailerSite p) (start := 141) (endPC := 153)
    (by cases p <;> decide) (by cases p <;> decide)

end RegScript.RVEmitLiterals
