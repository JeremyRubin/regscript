import RegScript.NanoCompiledMerkle
import RegScript.NanoCurveRoot
import RegScript.NanoArithmetic
import RegScript.ReleaseDirectory
import RegScript.NanoCircuitWord

namespace RegScript.NanoBase.DirectoryBank
open Std.Tactic.BVDecide CompiledMerkle

abbrev Word := BVExpr 32
private def le32 (x : Word) (k : BitVec 32) : Bit :=
  .un .not (.extract 32 1 (.bin (.append (.const 0#1) x rfl : BVExpr 33) .add
    (.const (BitVec.ofNat 33 (2^32-1-k.toNat)))))
private def le64 (x : BVExpr 64) (k : BitVec 64) : Bit :=
  .un .not (.extract 64 1 (.bin (.append (.const 0#1) x rfl : BVExpr 65) .add
    (.const (BitVec.ofNat 65 (2^64-1-k.toNat)))))
private def ext (x : Word) : BVExpr 64 := .append (.const 0#32) x rfl

private theorem le32_eq (a : BVExpr.Assignment) (x : Word) (k : BitVec 32) :
    flag a (le32 x k) = decide ((x.eval a).toNat ≤ k.toNat) := by
  unfold le32 flag
  change _ = (x.eval a).ule k
  have digits : BitVec.ofNat 33 (2^32-1-k.toNat) = (0#1 ++ ~~~k) := by
    apply BitVec.toNat_inj.mp
    simp only [BitVec.toNat_append, BitVec.toNat_not, BitVec.toNat_ofNat]
    simp only [Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    have := k.isLt
    omega
  simp only [BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_append,BVExpr.eval_const,
    BVBinOp.eval_add,BVUnOp.eval_not,digits]
  bv_decide

private theorem le64_eq (a : BVExpr.Assignment) (x : BVExpr 64) (k : BitVec 64) :
    flag a (le64 x k) = decide ((x.eval a).toNat ≤ k.toNat) := by
  unfold le64 flag
  change _ = (x.eval a).ule k
  have digits : BitVec.ofNat 65 (2^64-1-k.toNat) = (0#1 ++ ~~~k) := by
    apply BitVec.toNat_inj.mp
    simp only [BitVec.toNat_append, BitVec.toNat_not, BitVec.toNat_ofNat]
    simp only [Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    have := k.isLt
    omega
  simp only [BVExpr.eval_un,BVExpr.eval_extract,BVExpr.eval_bin,BVExpr.eval_append,BVExpr.eval_const,
    BVBinOp.eval_add,BVUnOp.eval_not,digits]
  bv_decide

private theorem pick_eq (p : Bit) (x y : Word) (a : BVExpr.Assignment) :
    (CurveRoot.pick p x y).eval a = if flag a p then x.eval a else y.eval a := CurveRoot.pick_eq ..

structure Wires where
  valid : Bit
  offset : Word
  capacity : Word
  width : Word
  stride : Word
  endOffset : BVExpr 64

/-- Multiply in 64 bits so a rejected u32 capacity cannot wrap back
into the allowed 520,000-byte arena. -/
def stage (used code cap : Word) : Wires :=
  let fixed := le32 code 520
  let width := CurveRoot.pick fixed code (.bin code .add (.const (BitVec.ofNat 32 (2^32-520))))
  let stride := CurveRoot.pick fixed code (.bin code .add (.const (BitVec.ofNat 32 (2^32-518))))
  let fin := .bin (ext used) .add (.bin (ext cap) .mul (ext stride))
  let ok := band (band (.un .not (le32 code 0)) (le32 code 1040))
    (band (.un .not (le32 cap 0)) (le64 fin 520000))
  ⟨ok,used,cap,width,stride,fin⟩

def read (a : BVExpr.Assignment) (p : Wires) : Option (ReleaseDirectory.Bank × Nat) :=
  if flag a p.valid then some
    (⟨(p.offset.eval a).toNat,(p.capacity.eval a).toNat,(p.width.eval a).toNat,(p.stride.eval a).toNat⟩,
    (p.endOffset.eval a).toNat)
  else none

private theorem minus (x : BitVec 32) (k : Nat) (enough : k ≤ x.toNat) :
    (x+(BitVec.ofNat 32 (2^32-k))).toNat = x.toNat-k := by
  have := x.isLt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.add_mod_mod]
  have sum : x.toNat+(2^32-k) = x.toNat-k+2^32 := by omega
  rw [sum,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem wide (x : Word) (a : BVExpr.Assignment) : ((ext x).eval a).toNat = (x.eval a).toNat := by
  change (0#32 ++ x.eval a).toNat = _
  rw [BitVec.toNat_append]
  simp

theorem stage_eq (a : BVExpr.Assignment) (u c k : Word) :
    read a (stage u c k) = (ReleaseDirectory.place (u.eval a).toNat (c.eval a).toNat (k.eval a).toNat).map
      fun b => (b,b.offset+b.capacity*b.stride) := by
  let p := stage u c k
  let used := (u.eval a).toNat
  let code := (c.eval a).toNat
  let cap := (k.eval a).toNat
  let w := if code ≤ 520 then code else code-520
  let s := if code ≤ 520 then w else w+2
  have shape : (p.width.eval a).toNat = w ∧ (p.stride.eval a).toNat = s := by
    change ((CurveRoot.pick (le32 c 520) c (.bin c .add (.const (BitVec.ofNat 32 (2^32-520))))).eval a).toNat = w ∧
      ((CurveRoot.pick (le32 c 520) c (.bin c .add (.const (BitVec.ofNat 32 (2^32-518))))).eval a).toNat = s
    simp only [pick_eq,le32_eq,decide_eq_true_eq]
    simp only [show (520 : BitVec 32).toNat = 520 by decide]
    by_cases fit : code ≤ 520
    · simp [w,s,fit,code]
    · have over : ¬(c.eval a).toNat ≤ 520 := fit
      have h1 := minus (c.eval a) 520 (by change 520 ≤ code; omega)
      have h2 := minus (c.eval a) 518 (by change 518 ≤ code; omega)
      rw [if_neg over,if_neg over]
      change _ = w ∧ _ = s
      rw [show w = code-520 by simp [w,fit], show s = code-520+2 by simp [s,w,fit]]
      exact ⟨h1,h2.trans (by change code-518=code-520+2; omega)⟩
  have total : (p.endOffset.eval a).toNat = used+cap*s := by
    change ((ext u).eval a+((ext k).eval a*(ext p.stride).eval a)).toNat = _
    have uc := (u.eval a).isLt
    have kc := (k.eval a).isLt
    have sc := (p.stride.eval a).isLt
    rw [shape.2] at sc
    have product := Nat.mul_le_mul (Nat.le_pred_of_lt kc) (Nat.le_pred_of_lt sc)
    change cap*s ≤ 4294967295*4294967295 at product
    rw [BitVec.toNat_add,BitVec.toNat_mul,wide,wide,wide,shape.2]
    change (used+(cap*s)%2^64)%2^64 = _
    rw [Nat.mod_eq_of_lt (a := cap*s) (by omega),Nat.mod_eq_of_lt (by dsimp [used]; omega)]
  have good : flag a p.valid = decide (0<code ∧ code ≤ 1040 ∧ 0<cap ∧ used+cap*s ≤ 520000) := by
    change flag a (band (band (.un .not (le32 c 0)) (le32 c 1040))
      (band (.un .not (le32 k 0)) (le64 p.endOffset 520000))) = _
    have inv (x : Bit) : flag a (.un .not x) = !(flag a x) := by simp [flag]
    simp [band_eq, inv, le32_eq, le64_eq, total, code, cap, Nat.pos_iff_ne_zero,Bool.and_assoc]
  change read a p = _
  unfold read ReleaseDirectory.place
  rw [good, total, shape.1, shape.2]
  change (if decide (0<code ∧ code ≤ 1040 ∧ 0<cap ∧ used+cap*s ≤ 520000) then
    some ((⟨used,cap,w,s⟩ : ReleaseDirectory.Bank),used+cap*s) else none) = _
  by_cases allowed : 0<code ∧ code≤1040 ∧ 0<cap
  · by_cases fit : used+cap*s ≤ 520000 <;> simp [allowed,fit,guard,failure,used,cap,w,s,code] at *
  · have bad : ¬(0<code ∧ code ≤ 1040 ∧ 0<cap ∧ used+cap*s ≤ 520000) :=
      fun h => allowed ⟨h.1,h.2.1,h.2.2.1⟩
    simp [bad,guard,show ¬(0<(c.eval a).toNat ∧ (c.eval a).toNat≤1040 ∧ 0<(k.eval a).toNat) from allowed,failure]

def encode (p : Wires) : BVExpr 193 :=
  .append p.valid (.append p.endOffset (.append p.offset (.append p.capacity (.append p.width p.stride rfl) rfl) rfl) rfl) rfl

def decode (v : BitVec 193) : Option (ReleaseDirectory.Bank × Nat) :=
  if v.getLsbD 192 then some
    (⟨(v.extractLsb' 96 32).toNat,(v.extractLsb' 64 32).toNat,
      (v.extractLsb' 32 32).toNat,(v.extractLsb' 0 32).toNat⟩,
    (v.extractLsb' 128 64).toNat)
  else none

private theorem decode_encode (a : BVExpr.Assignment) (p : Wires) : decode ((encode p).eval a) = read a p := by
  simp only [decode,encode,BVExpr.eval_append,read]
  rw [BitVec.getLsbD_append]
  simp only [show ¬192<192 by decide, if_false, Nat.sub_self]
  change (if flag a p.valid then _ else _) = _
  split
  · repeat' first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    simp
  · rfl

/-- Input variables 0, 1 and 2 carry the arena cursor, raw bank code
and slot capacity. All descriptor fields and the next cursor are
individually addressable in the 193-bit output. -/
def expression := encode (stage (.var 0) (.var 1) (.var 2))

def program := Circuit.wordProgram expression

theorem program_eq (a : BVExpr.Assignment) :
    (run program.body (program.input a)).map (decode ∘ program.read) =
      some ((ReleaseDirectory.place ((.var 0 : Word).eval a).toNat ((.var 1 : Word).eval a).toNat
        ((.var 2 : Word).eval a).toNat).map fun b => (b,b.offset+b.capacity*b.stride)) := by
  have h := Circuit.wordProgram_eq expression a
  change (run program.body (program.input a)).map program.read = some (expression.eval a) at h
  rw [← Option.map_map,h,Option.map_some,expression,decode_encode,stage_eq]

private def args (u c k : UInt32) : BVExpr.Assignment :=
  Lean.RArray.ofFn (fun i : Fin 3 => BVExpr.PackedBitVec.mk ((#v[u,c,k] : Vector UInt32 3)[i].toBitVec)) (by decide)

private theorem first (u c k : UInt32) :
    ((.var 0 : Word).eval (args u c k),(.var 1 : Word).eval (args u c k),(.var 2 : Word).eval (args u c k)) =
      (u.toBitVec,c.toBitVec,k.toBitVec) := by
  have each (i : Fin 3) : (.var i.val : Word).eval (args u c k) = (#v[u,c,k] : Vector UInt32 3)[i].toBitVec := by
    simp only [BVExpr.eval_var,BVExpr.Assignment.get,args]
    rw [Lean.RArray.get_ofFn _ _ i]; rfl
  exact Prod.ext (each 0) (Prod.ext (each 1) (each 2))

def evaluate (u c k : UInt32) := decode (program.compute (args u c k))

theorem evaluate_eq (u c k : UInt32) : evaluate u c k =
    (ReleaseDirectory.place u.toNat c.toNat k.toNat).map fun b => (b,b.offset+b.capacity*b.stride) := by
  rw [evaluate, program, Circuit.compute_eq, expression, decode_encode, stage_eq]
  have all := first u c k
  injection all with h h'
  injection h' with hc hk
  rw [h,hc,hk]
  rfl

def place (u c k : Nat) : Option ReleaseDirectory.Bank :=
  if u < 2^32 ∧ c < 2^32 ∧ k < 2^32 then (evaluate u.toUInt32 c.toUInt32 k.toUInt32).map Prod.fst else none

theorem place_eq : place = ReleaseDirectory.place := by
  funext u c k
  unfold place
  by_cases sized : u < 2^32 ∧ c < 2^32 ∧ k < 2^32
  · rw [if_pos sized, evaluate_eq]
    simp [Nat.mod_eq_of_lt sized.1,Nat.mod_eq_of_lt sized.2.1,Nat.mod_eq_of_lt sized.2.2,Function.comp_def]
  · rw [if_neg sized]
    unfold ReleaseDirectory.place
    by_cases good : 0 < c ∧ c ≤ 1040 ∧ 0 < k
    · let width := if c≤520 then c else c-520
      let stride := if c≤520 then width else width+2
      have positive : 0 < stride := by
        dsimp [stride,width]
        split <;> omega
      have cost : k ≤ k*stride := Nat.le_mul_of_pos_right _ positive
      have bound : ¬u + k*stride ≤ 520000 := by omega
      change none = (do
        guard (0<c ∧ c≤1040 ∧ 0<k)
        guard (u+k*stride≤520000)
        return (⟨u,k,width,stride⟩ : ReleaseDirectory.Bank))
      simp [good,bound,guard,failure]
    · simp [good,guard,failure]

private def packed (used code cap : Nat) : Option ReleaseDirectory.Bank := do
  guard (Arithmetic.lt 0 code && !Arithmetic.lt 1040 code && Arithmetic.lt 0 cap)
  let width := if Arithmetic.lt 520 code then Arithmetic.sub code 520 else code
  let stride := if Arithmetic.lt 520 code then Arithmetic.add width 2 else width
  guard (!Arithmetic.lt 520000 (Arithmetic.add used (Arithmetic.mul cap stride)))
  return ⟨used,cap,width,stride⟩

@[csimp] theorem place_packed : place = packed := by
  rw [place_eq]
  funext used code cap
  by_cases fixed : code ≤ 520 <;> simp [packed, ReleaseDirectory.place, fixed,
    show (520 < code) ↔ ¬code ≤ 520 by omega, and_assoc]

end RegScript.NanoBase.DirectoryBank
