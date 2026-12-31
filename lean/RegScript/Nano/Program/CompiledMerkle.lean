import RegScript.Nano.Circuit.BitFacts
import RegScript.Nano.Hashing.ShaMessage
import RegScript.Transaction

namespace RegScript.NanoBase.CompiledMerkle
open Std.Tactic.BVDecide ShaMessage

abbrev Bit := BVExpr 1
def flag (a : BVExpr.Assignment) (p : Bit) := (p.eval a).getLsbD 0
def band (x y : Bit) : Bit := .bin x .and y
private def bor (x y : Bit) : Bit := .bin x .or y
private def less (x y : ByteExpr) : Bit :=
  .extract 8 1 (.bin (.append (.const 0#1) (.un .not x) rfl : BVExpr 9) .add
    (.append (.const 0#1) y rfl))
def same (x y : ByteExpr) : Bit :=
  .un .not (.extract 8 1 (.bin (.append (.const 0#1) (.bin x .xor y) rfl : BVExpr 9) .add (.const 255#9)))
def mux (cond : Bit) (x y : ByteExpr) : ByteExpr :=
  let mask : ByteExpr := .replicate 8 cond rfl
  .bin (.bin x .and mask) .or (.bin y .and (.un .not mask))

private theorem less_eq (a : BVExpr.Assignment) (x y : ByteExpr) :
    flag a (less x y) = decide (byte a x < byte a y) := by
  unfold less flag byte
  simp only [BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append, BVExpr.eval_const,
    BVExpr.eval_un, BVUnOp.eval_not, BVBinOp.eval_add]
  exact BitFacts.lt _ _

theorem same_eq (a : BVExpr.Assignment) (x y : ByteExpr) :
    flag a (same x y) = (byte a x == byte a y) := by
  unfold same flag byte
  simp only [BVExpr.eval_extract, BVExpr.eval_bin, BVExpr.eval_append, BVExpr.eval_const,
    BVExpr.eval_un, BVUnOp.eval_not, BVBinOp.eval_add, BVBinOp.eval_xor]
  rw [BitFacts.same]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← UInt8.toBitVec_inj]

theorem mux_eq (a : BVExpr.Assignment) (p : Bit) (x y : ByteExpr) :
    byte a (mux p x y) = if flag a p then byte a x else byte a y := by
  apply UInt8.toBitVec_inj.mp
  unfold byte mux flag
  split <;> simp_all only [BVExpr.eval_bin, BVExpr.eval_un, BVExpr.eval_replicate, BVBinOp.eval_and,
    BVUnOp.eval_not, BVBinOp.eval_or] <;> rw [BitFacts.mask] <;> simp_all <;> exact BitVec.and_allOnes

theorem band_eq (a : BVExpr.Assignment) (x y : Bit) :
    flag a (band x y) = (flag a x && flag a y) := by simp [band, flag]
private theorem bor_eq (a : BVExpr.Assignment) (x y : Bit) :
    flag a (bor x y) = (flag a x || flag a y) := by simp [bor, flag]

private def lex : List ByteExpr → List ByteExpr → Bit
  | [], [] | _::_, [] => .const 0
  | [], _::_ => .const 1
  | x::xs, y::ys => bor (less x y) (band (same x y) (lex xs ys))

private theorem lex_eq (a : BVExpr.Assignment) (xs ys : List ByteExpr) :
    flag a (lex xs ys) = decide (xs.map (byte a) < ys.map (byte a)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lex, flag]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lex, flag]
    | cons y ys =>
      simp [lex, bor_eq, band_eq, less_eq, same_eq, ih, List.cons_lt_cons_iff, Bool.beq_eq_decide_eq]

def equal : List ByteExpr → List ByteExpr → Bit
  | [], [] => .const 1
  | x::xs, y::ys => band (same x y) (equal xs ys)
  | _, _ => .const 0

theorem equal_eq (a : BVExpr.Assignment) (xs ys : List ByteExpr) :
    flag a (equal xs ys) = (xs.map (byte a) == ys.map (byte a)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equal, flag]
  | cons x xs ih =>
    cases ys with
    | nil => simp [equal, flag]
    | cons y ys => simp [equal, band_eq, same_eq, ih]

private def pair (x y : List ByteExpr) : List ByteExpr :=
  (x++y).zipWith (mux (lex x y)) (y++x)

private theorem pair_eq (a : BVExpr.Assignment) (x y : List ByteExpr) :
    (pair x y).map (byte a) = if x.map (byte a) < y.map (byte a)
      then x.map (byte a) ++ y.map (byte a) else y.map (byte a) ++ x.map (byte a) := by
  have zip (c : Bit) (l r : List ByteExpr) (hl : l.length = r.length) :
      (l.zipWith (mux c) r).map (byte a) =
        if flag a c then l.map (byte a) else r.map (byte a) := by
    induction l generalizing r with
    | nil => cases r <;> simp_all
    | cons b bs ih =>
      cases r with
      | nil => simp at hl
      | cons d ds =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        simp only [List.zipWith_cons_cons, List.map_cons, mux_eq, ih ds hl]
        split <;> rfl
  rw [pair, zip _ _ _ (by simp [Nat.add_comm]), lex_eq]
  simp

private def tagged (tag : String) (payload : List ByteExpr) :=
  let t := (Hash.sha256 tag.toUTF8.data.toList).map literal
  digestExpr (t ++ t ++ payload)

private theorem tagged_eq (a : BVExpr.Assignment) (tag : String) (payload : List ByteExpr) :
    (tagged tag payload).map (byte a) = Host.tagged Hash.sha256 tag (payload.map (byte a)) := by
  simp [tagged, digestExpr_eq, Host.tagged, List.map_map, Function.comp_def, byte, literal]

def leaf (program : List ByteExpr) :=
  tagged "TapLeaf" (literal 0xda :: (Host.compact program.length).map literal ++ program)

theorem leaf_eq (a : BVExpr.Assignment) (p : List ByteExpr) :
    (leaf p).map (byte a) = Host.tagged Hash.sha256 "TapLeaf" (0xda :: Host.varBytes (p.map (byte a))) := by
  simp [leaf, tagged_eq, Host.varBytes, List.map_map, Function.comp_def, byte, literal]

def root (siblings initial : List ByteExpr) :=
  ((List.range (siblings.length/32)).foldl (fun (r,rest) _ =>
    (tagged "TapBranch" (pair r (rest.take 32)), rest.drop 32)) (initial,siblings)).1

theorem root_eq (a : BVExpr.Assignment) (siblings initial : List ByteExpr) :
    (root siblings initial).map (byte a) =
      Host.merkleRoot Hash.sha256 (siblings.map (byte a)) (initial.map (byte a)) := by
  unfold root Host.merkleRoot
  simp only [List.length_map]
  generalize List.range (siblings.length/32) = blocks
  induction blocks generalizing siblings initial with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih, tagged_eq, pair_eq]
    simp [List.map_take, List.map_drop]

/-- Program bytes, all sibling bytes and spent script bytes are the
three consecutive input fields. Only their extents shape the body. -/
private def check (program siblings script : List ByteExpr) : Bit :=
  equal script (literal 0x52 :: literal 0x20 :: root siblings (leaf program))

private theorem check_eq (a : BVExpr.Assignment) (p path s : List ByteExpr) :
    flag a (check p path s) =
      (s.map (byte a) == [0x52,0x20] ++ Host.merkleRoot Hash.sha256 (path.map (byte a))
        (Host.tagged Hash.sha256 "TapLeaf" (0xda :: Host.varBytes (p.map (byte a))))) := by
  simp only [check, equal_eq, List.map_cons, root_eq, leaf_eq]
  rfl

private def expression (p path s : Nat) : Bit :=
  let bs := symbolic (p+path+s)
  check (bs.take p) ((bs.drop p).take path) (bs.drop (p+path))

def circuit (programBytes pathBytes scriptBytes : Nat) :=
  Circuit.wordProgram (expression programBytes pathBytes scriptBytes)

def packed (p : Vector UInt8 n) (path : Vector UInt8 m) (s : Vector UInt8 k) := p ++ path ++ s

def committed (program path script : Bytes) : Bool :=
  script == [0x52,0x20] ++ Host.merkleRoot Hash.sha256 path
    (Host.tagged Hash.sha256 "TapLeaf" (0xda :: Host.varBytes program))

private theorem expression_eq (p : Vector UInt8 n) (path : Vector UInt8 m) (s : Vector UInt8 k) :
    flag (assignment (packed p path s)) (expression n m k) = committed p.toList path.toList s.toList := by
  simp only [expression, check_eq, List.map_take, List.map_drop, bytes_eq]
  simp only [packed, Vector.toList_append, committed]
  rw [List.drop_left' (l₁ := p.toList ++ path.toList) (by simp),
    List.append_assoc, List.take_left' (l₁ := p.toList) (by simp),
    List.drop_left' (l₁ := p.toList) (by simp), List.take_left' (l₁ := path.toList) (by simp)]

/-- The one output bit is the raw script commitment check. It covers
the CompactSize prefix, both tagged hashes, sibling ordering at every
height and the two-byte script prefix. -/
theorem circuit_eq (p : Vector UInt8 n) (path : Vector UInt8 m) (s : Vector UInt8 k) :
    let prog := circuit n m k
    (run prog.body (prog.input (assignment (packed p path s)))).map (fun f => (prog.read f).getLsbD 0) =
      some (committed p.toList path.toList s.toList) := by
  have h := Circuit.wordProgram_eq (expression n m k) (assignment (packed p path s))
  dsimp only
  change (run (circuit n m k).body ((circuit n m k).input (assignment (packed p path s)))).map (circuit n m k).read = _ at h
  rw [← Function.comp_def (f := fun v : BitVec 1 => v.getLsbD 0), ← Option.map_map, h]
  exact congrArg some (expression_eq p path s)

def compute (p : Vector UInt8 n) (path : Vector UInt8 m) (s : Vector UInt8 k) :=
  ((circuit n m k).compute (assignment (packed p path s))).getLsbD 0

theorem compute_eq (p : Vector UInt8 n) (path : Vector UInt8 m) (s : Vector UInt8 k) :
    compute p path s = committed p.toList path.toList s.toList := by
  unfold compute circuit
  rw [Circuit.compute_eq]
  exact expression_eq p path s

end RegScript.NanoBase.CompiledMerkle
