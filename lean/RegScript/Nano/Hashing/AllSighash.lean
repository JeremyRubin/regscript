import RegScript.Nano.Circuit.BitFacts
import RegScript.Nano.Program.CompiledSighash
import RegScript.Nano.Circuit.InputFields

namespace RegScript.NanoBase.AllSighash
open Std.Tactic.BVDecide ShaMessage

private abbrev Menu (α : Type) := Fin 7 → Option α
private def codes : Vector UInt8 7 := #v[0,1,2,3,129,130,131]

private def same (b : ByteExpr) (v : UInt8) : BVExpr 1 :=
  .un .not (.extract 8 1 (.bin (.append (.const 0#1) (.bin b .xor (literal v)) rfl : BVExpr 9) .add (.const 255#9)))

private def pick (p : BVExpr 1) (x y : BVExpr 257) : BVExpr 257 :=
  let mask := (.replicate 257 p rfl : BVExpr 257)
  .bin (.bin x .and mask) .or (.bin y .and (.un .not mask))

private theorem pick_eq (a : BVExpr.Assignment) (b : ByteExpr) (v : UInt8) (x y : BVExpr 257) :
    (pick (same b v) x y).eval a = if byte a b = v then x.eval a else y.eval a := by
  have eq : ((same b v).eval a).getLsbD 0 = (byte a b == v) := by
    simp only [same, literal, BVExpr.eval_un, BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append,
      BVExpr.eval_const, BVUnOp.eval_not, BVBinOp.eval_add, BVBinOp.eval_xor, byte]
    rw [BitFacts.same]
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq, ← UInt8.toBitVec_inj]
  have bit (k : BitVec 1) (p q : BitVec 257) :
      (p &&& k.replicate 257) ||| (q &&& ~~~(k.replicate 257)) =
        if k.getLsbD 0 then p else q := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    split <;> rename_i c <;>
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_replicate,
        Nat.one_mul, hi, decide_true, Bool.true_and, Nat.mod_one] <;> simp_all
  simp only [pick, BVExpr.eval_bin, BVExpr.eval_un, BVExpr.eval_replicate, BVBinOp.eval_and,
    BVBinOp.eval_or, BVUnOp.eval_not, bit, eq, beq_iff_eq]

private def layouts (m : Menu Preimage.Message) : Menu Preimage.Layout := fun i => (m i).map Preimage.layout
private def widths (m : Menu Preimage.Layout) : Fin 8 → Nat :=
  Fin.cases 1 fun i => (m i).elim 0 Preimage.width

private def payload (m : Menu Preimage.Message) (t : UInt8) : Fin 8 → Bytes :=
  Fin.cases [t] fun i => (m i).elim [] Preimage.inputs

private theorem widths_eq (m : Menu Preimage.Message) (t : UInt8) :
    widths (layouts m) = (fun i => (payload m t i).length) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · cases h : m j <;> simp [widths, layouts, payload, h, Preimage.width_layout]

private def arm (m : Menu Preimage.Layout) (i : Fin 7) : BVExpr 257 :=
  match m i with
  | none => .const 0
  | some p => .append (.const 1#1) (hashExpr (Preimage.wires p (InputFields.field (widths m) i.succ))) rfl

private def expression (m : Menu Preimage.Layout) : BVExpr 257 :=
  let t := (InputFields.field (widths m) 0).headD (literal 0)
  (List.finRange 7).foldr (fun i rest => pick (same t codes[i]) (arm m i) rest) (.const 0)

def circuit (slots : Fin 7 → Option Preimage.Layout) := Circuit.wordProgram (expression slots)

def result (x : BitVec 257) : Option Bytes :=
  if x.getLsbD 256 then some (decode (x.extractLsb' 0 256)) else none

private theorem result_append (x : BitVec 256) : result (1#1 ++ x) = some (decode x) := by
  have h : (1#1 ++ x).getLsbD 256 = true := by rw [BitVec.getLsbD_append]; rfl
  rw [result, h, if_pos rfl, BitVec.extractLsb'_append_eq_right]

private theorem flag_eq (m : Menu Preimage.Message) (t : UInt8) :
    byte (assignment (InputFields.bytes (payload m t)))
      ((InputFields.field (widths (layouts m)) 0).headD (literal 0)) = t := by
  rw [widths_eq m t]
  have h := InputFields.field_eq (payload m t) 0
  rw [← List.headD_map (f := byte (assignment (InputFields.bytes (payload m t)))), h]
  rfl

private theorem arm_eq (m : Menu Preimage.Message) (t : UInt8) (i : Fin 7) :
    result ((arm (layouts m) i).eval (assignment (InputFields.bytes (payload m t)))) =
      (m i).map (fun p => Hash.sha256 (Preimage.denote p)) := by
  cases h : m i with
  | none => simp [arm, layouts, h, result]
  | some p =>
    simp only [arm, layouts, h, Option.map_some, BVExpr.eval_append, BVExpr.eval_const,
      result_append, hashExpr_eq]
    rw [Preimage.wires_eq p _ _ []]
    simp only [List.append_nil]
    rw [widths_eq m t, InputFields.field_eq]
    simp [payload, h]

private def select (m : Menu Preimage.Message) (t : UInt8) (ls : List (Fin 7)) :=
  ls.foldr (fun i rest => if t = codes[i] then (m i).map (fun p => Hash.sha256 (Preimage.denote p)) else rest) none

private theorem expression_eq (m : Menu Preimage.Message) (t : UInt8) :
    result ((expression (layouts m)).eval (assignment (InputFields.bytes (payload m t)))) =
      select m t (List.finRange 7) := by
  unfold expression select
  dsimp only
  generalize List.finRange 7 = ls
  induction ls with
  | nil => simp [result]
  | cons i ls ih =>
    simp only [List.foldr_cons, pick_eq, flag_eq]
    by_cases h : t = codes[i]
    · rw [if_pos h, if_pos h]; exact arm_eq m t i
    · rw [if_neg h, if_neg h]; exact ih

private def menu (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes) (site : Nat) :
    Menu Preimage.Message := fun i => CompiledSighash.plan tx idx leaf annex site codes[i]

private theorem select_eq (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes) (site : Nat) (t : UInt8) :
    select (menu tx idx leaf annex site) t (List.finRange 7) = Host.sighash Hash.sha256 tx idx leaf annex site t := by
  let run := CompiledSighash.plan tx idx leaf annex site
  have ref (b : UInt8) :
      (run b).map (fun p => Hash.sha256 (Preimage.denote p)) = Host.sighash Hash.sha256 tx idx leaf annex site b := by
    rw [← CompiledSighash.evaluate_eq]
    rw [CompiledSighash.evaluate, show Preimage.compute = (fun p => Hash.sha256 (Preimage.denote p)) from funext Preimage.compute_eq]
  have cover : List.map (fun i : Fin 7 => codes[i]) (List.finRange 7) = [0,1,2,3,129,130,131] := by decide
  have pickList (ls : List (Fin 7)) : select (menu tx idx leaf annex site) t ls =
      if t ∈ ls.map (fun i => codes[i]) then Host.sighash Hash.sha256 tx idx leaf annex site t else none := by
    induction ls with
    | nil => simp [select]
    | cons i ls ih =>
      by_cases h : t = codes[i]
      · simp [select, h, menu, ← ref, run]
      · simp only [select, List.foldr_cons, List.map_cons, List.mem_cons] at *
        simpa only [h, if_false, false_or] using ih
  rw [pickList, cover]
  split
  · rfl
  · rename_i h
    simp [Host.sighash, h, guard, failure]

def program (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes) (site : Nat) :=
  circuit (layouts (menu tx idx leaf annex site))

def arguments (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes)
    (site : Nat) (t : UInt8) :=
  assignment (InputFields.bytes (payload (menu tx idx leaf annex site) t))

/-- Each slot is an ordered gather of raw input bytes, with no externally
supplied intermediate hashes. The mode byte is a separate input. The
body and its output pins are identical for all 256 possible flag values. -/
def evaluate (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes)
    (site : Nat) (t : UInt8) : Option Bytes :=
  result ((program tx idx leaf annex site).compute (arguments tx idx leaf annex site t))

theorem evaluate_eq : evaluate = Host.sighash Hash.sha256 := by
  funext tx idx leaf annex site t
  rw [evaluate, program, arguments, circuit, Circuit.compute_eq, expression_eq, select_eq]

theorem circuit_eq (tx : Host.Tx) (idx : UInt32) (leaf : Bytes) (annex : Option Bytes) (site : Nat) (t : UInt8) :
    let p := program tx idx leaf annex site
    (run p.body (p.input (arguments tx idx leaf annex site t))).map (fun f => result (p.read f)) =
      some (Host.sighash Hash.sha256 tx idx leaf annex site t) := by
  let m := menu tx idx leaf annex site
  let p := circuit (layouts m)
  have h := Circuit.wordProgram_eq (expression (layouts m)) (assignment (InputFields.bytes (payload m t)))
  change (run p.body (p.input (assignment (InputFields.bytes (payload m t))))).map p.read = _ at h
  change (run p.body (p.input (assignment (InputFields.bytes (payload m t))))).map (fun f => result (p.read f)) = _
  rw [← Function.comp_def (f := result), ← Option.map_map, h, Option.map_some, expression_eq, select_eq]

@[csimp] private theorem evaluate_packed : evaluate = CompiledSighash.packed := by
  rw [← CompiledSighash.evaluate_packed, evaluate_eq, CompiledSighash.evaluate_eq]

end RegScript.NanoBase.AllSighash
