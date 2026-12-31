import RegScript.Nano.Circuit.BitFacts
import RegScript.Packed
import RegScript.Nano.Values.ValueNumber

set_option maxRecDepth 12000

namespace RegScript.NanoBase.ValueALU
open Std.Tactic.BVDecide CompiledMerkle ShaMessage ValueProgram

abbrev Word := BVExpr 64

/-- Numeric words use little-endian bytes in the same physical rows as
ordinary registers and bank slots. -/
def word (v : Word) : Row :=
  fixed ((List.range 8).map fun i => BVExpr.extract (8*i) 8 v)

theorem word_eq (v : Word) (a : BVExpr.Assignment) :
    read ((word v).eval a) = ReleaseWords.word (v.eval a).toNat := by
  rw [word,fixed_eq _ _ (by simp)]
  simp only [ReleaseWords.word,VM.bigEndian,List.map_reverse,List.reverse_reverse,List.map_map]
  apply List.map_congr_left
  intro i _
  apply UInt8.toNat_inj.mp
  change ((v.eval a).extractLsb' (8*i) 8).toNat = ((v.eval a).toNat >>> (8*i))%256
  rfl

def boolean (b : Bit) : Row :=
  HeaderFacts.select b (ValueProgram.literal (ReleaseWords.predicate true))
    (ValueProgram.literal (ReleaseWords.predicate false))

theorem boolean_eq (b : Bit) (a : BVExpr.Assignment) :
    read ((boolean b).eval a) = ReleaseWords.predicate (flag a b) := by
  rw [boolean,HeaderFacts.select_eq]
  cases flag a b <;> exact literal_eq _ a (by decide)

inductive Kind where
  | add | sub | eq | lt | mul
  deriving Repr, DecidableEq

/-- Reserve the second result for MUL's high destination. Both rows
are computed before either destination is overwritten. -/
structure Outputs where
  lo : Row
  hi : Option Row

private def equal (x y : Word) : Bit := .un .not (Field.nonzero (.bin x .xor y))
private def less (x y : Word) : Bit :=
  .extract 64 1 (.bin (Field.widen (.un .not x)) .add (Field.widen y))

private def extend (x : Word) : BVExpr 128 := .append (.const 0#64) x rfl

def fullProduct (a b : Word) : BVExpr 128 := .bin (extend a) .mul (extend b)

/-- Both addends enter the low half. Carry propagation runs across
the entire 128-bit sum before either output is selected. -/
def mulAdd (a b c d : Word) : BVExpr 128 :=
  .bin (.bin (fullProduct a b) .add (extend c)) .add (extend d)

def productRows (total : BVExpr 128) : Outputs :=
  ⟨word (.extract 0 64 total),some (word (.extract 64 64 total))⟩

def alu (op : Kind) (x y : Word) : Outputs :=
  match op with
  | .add => ⟨word (.bin x .add y),none⟩
  | .sub => ⟨word (.bin x .add (.bin (.un .not y) .add (.const 1))),none⟩
  | .eq => ⟨boolean (equal x y),none⟩
  | .lt => ⟨boolean (less x y),none⟩
  | .mul => productRows (fullProduct x y)

def observe (a : BVExpr.Assignment) (out : Outputs) : Bytes × Option Bytes :=
  (read (out.lo.eval a),out.hi.map fun r => read (r.eval a))

def expected (op : Kind) (x y : UInt64) : Bytes × Option Bytes :=
  match op with
  | .add => (ReleaseWords.word (x.toNat+y.toNat),none)
  | .sub => (ReleaseWords.word (x-y).toNat,none)
  | .eq => (ReleaseWords.predicate (x == y),none)
  | .lt => (ReleaseWords.predicate (x < y),none)
  | .mul => (ReleaseWords.word (x.toNat*y.toNat),some (ReleaseWords.word (x.toNat*y.toNat / 2^64)))

private theorem wrap (z : Nat) : ReleaseWords.word (z%2^64) = ReleaseWords.word z := by
  have h := VM.bigEndian_unsigned (VM.bigEndian z 8)
  have size : (VM.bigEndian z 8).length = 8 := by simp [VM.bigEndian]
  rw [size,VM.unsigned_bigEndian_mod] at h
  exact congrArg List.reverse h

theorem mulAdd_eq (a b c d : Word) (env : BVExpr.Assignment) :
    ((mulAdd a b c d).eval env).toNat =
      (a.eval env).toNat * (b.eval env).toNat + (c.eval env).toNat + (d.eval env).toNat := by
  have fits := Packed.muladd_fits ⟨a.eval env⟩ ⟨b.eval env⟩ ⟨c.eval env⟩ ⟨d.eval env⟩
  simp only [mulAdd,fullProduct,extend,BVExpr.eval_bin,BVBinOp.eval_add,BVBinOp.eval_mul,
    BVExpr.eval_append,BVExpr.eval_const,BitVec.toNat_add,BitVec.toNat_mul,BitVec.toNat_append,
    BitVec.toNat_zero,Nat.zero_shiftLeft,Nat.zero_or,Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt fits

theorem productRows_eq (total : BVExpr 128) (env : BVExpr.Assignment) :
    observe env (productRows total) =
      (ReleaseWords.word (total.eval env).toNat,
        some (ReleaseWords.word ((total.eval env).toNat / 2^64))) := by
  simp only [observe,productRows,Option.map_some,word_eq,BVExpr.eval_extract,
    BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one,wrap]

private theorem equal_eq (x y : Word) (a : BVExpr.Assignment) :
    flag a (equal x y) = (UInt64.ofBitVec (x.eval a) == UInt64.ofBitVec (y.eval a)) := by
  simp only [equal,flag,BVExpr.eval_un,BVUnOp.eval_not,BitVec.getLsbD_not]
  change (!(((Field.nonzero (.bin x .xor y)).eval a).getLsbD 0)) = _
  rw [Field.nonzero_eq]
  change (!decide ((x.eval a ^^^ y.eval a).toNat ≠ 0)) = _
  by_cases eq : x.eval a = y.eval a
  · simp [eq]
  · have nz : x.eval a ^^^ y.eval a ≠ 0 := by bv_normalize
    have hn : (x.eval a ^^^ y.eval a).toNat ≠ 0 := fun h => nz (BitVec.toNat_inj.mp h)
    have h : UInt64.ofBitVec (x.eval a) ≠ UInt64.ofBitVec (y.eval a) := fun same => eq (congrArg UInt64.toBitVec same)
    rw [beq_eq_false_iff_ne.mpr h]; exact congrArg Bool.not (decide_eq_true hn)

private theorem less_eq (x y : Word) (a : BVExpr.Assignment) :
    flag a (less x y) = decide (UInt64.ofBitVec (x.eval a) < UInt64.ofBitVec (y.eval a)) := by
  change (((0#1 ++ ~~~(x.eval a))+(0#1 ++ y.eval a)).extractLsb' 64 1).getLsbD 0 = _
  exact BitFacts.lt _ _

theorem alu_eq (op : Kind) (x y : Word) (a : BVExpr.Assignment) :
    observe a (alu op x y) = expected op ⟨x.eval a⟩ ⟨y.eval a⟩ := by
  cases op with
  | add =>
    simp only [observe,alu,expected,Option.map_none,word_eq,BVExpr.eval_bin,BVBinOp.eval_add,BitVec.toNat_add,wrap]
    rfl
  | sub =>
    simp only [observe,alu,expected,Option.map_none,word_eq,BVExpr.eval_bin,BVBinOp.eval_add,BVExpr.eval_un,BVUnOp.eval_not,BVExpr.eval_const]
    have sub (m n : BitVec 64) : m + (~~~n+1) = m-n := by rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]; rfl
    rw [sub]; rfl
  | eq => simp only [observe,alu,expected,Option.map_none,boolean_eq,equal_eq]
  | lt => simp only [observe,alu,expected,Option.map_none,boolean_eq,less_eq]
  | mul =>
    let t := (0#64 ++ x.eval a)*(0#64 ++ y.eval a)
    have val : t.toNat = (x.eval a).toNat*(y.eval a).toNat := by
      dsimp only [t]
      rw [BitVec.toNat_mul,BitVec.toNat_append (0#64) (x.eval a),BitVec.toNat_append (0#64) (y.eval a)]
      simp only [BitVec.toNat_zero,Nat.zero_shiftLeft,Nat.zero_or]
      have bound := Nat.mul_lt_mul_of_lt_of_le (x.eval a).isLt (Nat.le_of_lt (y.eval a).isLt) (by decide)
      exact Nat.mod_eq_of_lt bound
    rw [alu,productRows_eq]
    change (ReleaseWords.word t.toNat,some (ReleaseWords.word (t.toNat / 2^64))) = _
    rw [val]
    rfl

/-- Bit 8343 indicates success, bit 8342 enables the high write,
and the two value rows occupy the low 8342 bits. -/
abbrev Packet := BVExpr (1+(1+(Width+Width)))

private def pack (out : Outputs) : Packet :=
  let p : BVExpr (Width+Width) := .append (out.hi.getD (.const 0)) out.lo rfl
  .append (.const 1#1) (.append (.const (BitVec.ofBool out.hi.isSome)) p rfl) rfl

def packet (v : BitVec (1+(1+(Width+Width)))) : Option (Bytes × Option Bytes) :=
  if v.getLsbD (1+(Width+Width)) then
    some (read (v.extractLsb' 0 Width),
      if v.getLsbD (Width+Width) then some (read (v.extractLsb' Width Width)) else none)
  else none

private theorem packet_pack (out : Outputs) (a : BVExpr.Assignment) :
    packet ((pack out).eval a) = some (observe a out) := by
  have obs (v h : BitVec Width) (t : BitVec 1) :
      packet (1#1 ++ (t ++ (h ++ v))) = some (read v,if t.getLsbD 0 then some (read h) else none) := by
    let fmt := 1#1 ++ (t ++ (h ++ v))
    have ok : fmt.getLsbD (1+(Width+Width)) = true := by
      simp [fmt,BitVec.getLsbD_append]
    have hi : fmt.getLsbD (Width+Width) = t.getLsbD 0 := by
      simp only [fmt,BitVec.getLsbD_append,show Width+Width < 1+(Width+Width) by omega,
        if_true,Nat.lt_irrefl,if_false,Nat.sub_self]
    have lo : fmt.extractLsb' 0 Width = v := by
      change ((1#1 ++ (t ++ (h ++ v))).extractLsb' 0 Width) = _
      rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_of_add_le (by decide),
        BitVec.extractLsb'_append_eq_right]
    have top : fmt.extractLsb' Width Width = h := by
      change ((1#1 ++ (t ++ (h ++ v))).extractLsb' Width Width) = _
      rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),BitVec.extractLsb'_append_eq_of_add_le (by decide),
        BitVec.extractLsb'_append_eq_left]
    change (if fmt.getLsbD _ then some (_,if fmt.getLsbD _ then some _ else none) else none) = _
    rw [ok,hi,lo,top]; rfl
  obtain ⟨v,_|h⟩ := out <;>
    simp only [pack,observe,Option.isSome_none,Option.isSome_some,Option.getD_none,Option.getD_some,
      BVExpr.eval_append,BVExpr.eval_const,obs,Option.map_none,Option.map_some] <;> rfl

def cases : List (UInt8 × Kind) := [(4,.add),(5,.sub),(6,.eq),(7,.lt),(0x20,.mul)]

private def route (op : ByteExpr) (x y : Word) : List (UInt8 × Kind) → Packet
  | [] => .const 0
  | (tag,k)::ks => HeaderFacts.select (same op (ShaMessage.literal tag)) (pack (alu k x y)) (route op x y ks)

private def lookup (op : UInt8) : List (UInt8 × Kind) → Option Kind
  | [] => none
  | (tag,k)::ks => if op == tag then some k else lookup op ks

def outcome (op : UInt8) (x y : UInt64) := (lookup op cases).map (fun kind => expected kind x y)

theorem outcome_eq (op : UInt8) (x y : UInt64) : outcome op x y =
    (match op with
    | 4 => some (expected .add x y)
    | 5 => some (expected .sub x y)
    | 6 => some (expected .eq x y)
    | 7 => some (expected .lt x y)
    | 0x20 => some (expected .mul x y)
    | _ => none) := by
  have route : ∀ i : Fin 256, lookup i.val.toUInt8 cases =
      (match i.val.toUInt8 with
      | 4 => some .add | 5 => some .sub | 6 => some .eq | 7 => some .lt
      | 32 => some .mul | _ => none) := by decide +kernel
  have routed := route op.toFin
  simp at routed
  rw [outcome,routed]
  split <;> rfl

private theorem route_eq (op : ByteExpr) (x y : Word) (ks : List (UInt8 × Kind)) (a : BVExpr.Assignment) :
    packet ((route op x y ks).eval a) = (lookup (byte a op) ks).map
      (fun kind => expected kind ⟨x.eval a⟩ ⟨y.eval a⟩) := by
  induction ks with
  | nil => simp [route,lookup,packet]
  | cons ent ks ih =>
    rcases ent with ⟨tag,k⟩
    simp only [route,lookup,HeaderFacts.select_eq,same_eq]
    change packet (if byte a op == tag then _ else _) = _
    split <;> simp [packet_pack,alu_eq, *]

/-- The opcode, selector bytes and complete logical operands are frame
inputs. Only the maximum payload lengths specialize the instruction. -/
def instruction (nx ny : Nat) (op sx sy : ByteExpr) (x y : Row) : Packet :=
  let a := ValueNumber.result nx sx x
  let b := ValueNumber.result ny sy y
  HeaderFacts.select (band (.extract 64 1 a) (.extract 64 1 b))
    (route op (.extract 0 64 a) (.extract 0 64 b) cases) (.const 0)

def reference (op sx sy : UInt8) (x y : Bytes) := do
  let a ← ReleaseWords.numeric sx x
  let b ← ReleaseWords.numeric sy y
  outcome op a b

theorem instruction_eq (nx ny : Nat) (op sx sy : ByteExpr) (x y : Row) (a : BVExpr.Assignment)
    (hx : ValueNumber.Sufficient nx (byte a sx) (read (x.eval a)))
    (hy : ValueNumber.Sufficient ny (byte a sy) (read (y.eval a))) :
    packet ((instruction nx ny op sx sy x y).eval a) =
      reference (byte a op) (byte a sx) (byte a sy) (read (x.eval a)) (read (y.eval a)) := by
  have take (v : BVExpr 65) : flag a (.extract 64 1 v) = (v.eval a).getLsbD 64 := by
    simp only [flag,BVExpr.eval_extract,BitVec.getLsbD_extractLsb']; rfl
  simp only [instruction,HeaderFacts.select_eq,band_eq,take,reference,
    ← ValueNumber.result_eq nx sx x a hx,← ValueNumber.result_eq ny sy y a hy,ValueNumber.decode]
  have zero : packet 0 = none := by simp [packet]
  rw [apply_ite packet]
  have observed (o : UInt8) (u w : UInt64) :
      (lookup o cases).map (fun kind => expected kind u w) = outcome o u w := rfl
  simp only [route_eq,BVExpr.eval_extract,BVExpr.eval_const,zero,observed]
  let l := (ValueNumber.result nx sx x).eval a
  let r := (ValueNumber.result ny sy y).eval a
  change (if l.getLsbD 64 && r.getLsbD 64 then outcome _ _ _ else none) =
    (do let left ← (if l.getLsbD 64 then some _ else none)
        let right ← (if r.getLsbD 64 then some _ else none)
        outcome _ left right)
  cases hl : l.getLsbD 64 <;> cases hr : r.getLsbD 64 <;> rfl

/-- Every writable arithmetic result is a live row, including the
high product word and the eight-byte representation of false. -/
def livePacket (v : BitVec (1+(1+(Width+Width)))) :=
  v.getLsbD (1+(Width+Width))=true → v.getLsbD 0=true ∧ (v.getLsbD (Width+Width)=true → v.getLsbD Width=true)

private theorem fixedLive (xs : List ByteExpr) (a : BVExpr.Assignment) : ((fixed xs).eval a).getLsbD 0=true := by
  change (((BVExpr.eval a (.extract 0 4160 (ByteOutput.pack xs))) ++ (BitVec.ofNat 10 xs.length ++ 1#1)).getLsbD 0)=true
  simp only [BitVec.getLsbD_append,show 0<11 by decide,show 0<1 by decide,if_true];rfl

private theorem boolLive (b : Bit) (a : BVExpr.Assignment) : ((boolean b).eval a).getLsbD 0=true := by
  rw [boolean,HeaderFacts.select_eq];split <;> apply fixedLive

private theorem packedLive (v : Row) (h : Option Row) (a : BVExpr.Assignment)
    (lo : (v.eval a).getLsbD 0=true) (hi : ∀ x,h=some x → (x.eval a).getLsbD 0=true) :
    livePacket ((pack ⟨v,h⟩).eval a) := by
  have parts (l top : BitVec Width) (tag : BitVec 1) :
      livePacket (1#1 ++ (tag ++ (top ++ l))) ↔ (l.getLsbD 0=true ∧ (tag.getLsbD 0=true → top.getLsbD 0=true)) := by
    let v := 1#1 ++ (tag ++ (top ++ l))
    have lo_ : v.getLsbD 0=l.getLsbD 0 := by
      simp only [v,BitVec.getLsbD_append,show 0<1+(Width+Width) by decide,show 0<Width+Width by decide,show 0<Width by decide,if_true]
    have hi_ : v.getLsbD Width=top.getLsbD 0 := by
      simp only [v,BitVec.getLsbD_append,show Width<1+(Width+Width) by decide,show Width<Width+Width by decide,if_true,Nat.lt_irrefl,if_false,Nat.sub_self]
    have wide_ : v.getLsbD (Width+Width)=tag.getLsbD 0 := by
      simp only [v,BitVec.getLsbD_append,show Width+Width<1+(Width+Width) by omega,if_true,Nat.lt_irrefl,if_false,Nat.sub_self]
    have ok : v.getLsbD (1+(Width+Width))=true := by simp [v,BitVec.getLsbD_append]
    change (_ → v.getLsbD 0=true ∧ (v.getLsbD (Width+Width)=true → v.getLsbD Width=true)) ↔ _
    rw [ok,lo_,wide_,hi_];simp
  cases h with
  | none =>
    apply (parts (v.eval a) 0 0).2
    exact ⟨lo,by decide⟩
  | some x =>
    apply (parts (v.eval a) (x.eval a) 1).2
    exact ⟨lo,fun _ => hi x rfl⟩

/-- ValueNumber places each validity flag immediately above its word.
A failed fourth read suppresses both writes, just like a failed first. -/
def mulAddPacket (a b c d : BVExpr 65) : Packet :=
  let valid := fun (x : BVExpr 65) => BVExpr.extract 64 1 x
  let low := fun (x : BVExpr 65) => BVExpr.extract 0 64 x
  HeaderFacts.select (band (band (valid a) (valid b)) (band (valid c) (valid d)))
    (pack (productRows (mulAdd (low a) (low b) (low c) (low d)))) (.const 0)

theorem mulAddPacket_live (a b c d : BVExpr 65) (env : BVExpr.Assignment) :
    livePacket ((mulAddPacket a b c d).eval env) := by
  rw [mulAddPacket,HeaderFacts.select_eq]
  split
  · apply packedLive
    · apply fixedLive
    · intro r eq; cases eq; apply fixedLive
  · simp [livePacket]

theorem mulAddPacket_eq (a b c d : BVExpr 65) (env : BVExpr.Assignment) :
    packet ((mulAddPacket a b c d).eval env) = (do
      let x ← ValueNumber.decode (a.eval env)
      let y ← ValueNumber.decode (b.eval env)
      let z ← ValueNumber.decode (c.eval env)
      let carry ← ValueNumber.decode (d.eval env)
      let total := x.toNat*y.toNat + z.toNat + carry.toNat
      return (ReleaseWords.word total, some (ReleaseWords.word (total / 2^64)))) := by
  have take (v : BVExpr 65) : flag env (.extract 64 1 v) = (v.eval env).getLsbD 64 := by
    simp only [flag,BVExpr.eval_extract,BitVec.getLsbD_extractLsb']; rfl
  have zero : packet 0 = none := by simp [packet]
  simp only [mulAddPacket,HeaderFacts.select_eq,band_eq,take,apply_ite packet,packet_pack,
    productRows_eq,mulAdd_eq,BVExpr.eval_extract,BVExpr.eval_const,zero,ValueNumber.decode]
  cases (a.eval env).getLsbD 64 <;> cases (b.eval env).getLsbD 64 <;>
    cases (c.eval env).getLsbD 64 <;> cases (d.eval env).getLsbD 64 <;> rfl

private theorem aluLive (kind : Kind) (x y : Word) (a : BVExpr.Assignment) :
    livePacket ((pack (alu kind x y)).eval a) := by
  cases kind <;> apply packedLive <;> first
    | apply fixedLive
    | apply boolLive
    | intro r eq; contradiction
    | intro r eq; cases eq; apply fixedLive

private theorem routedLive (op : ByteExpr) (x y : Word) (ks : List (UInt8 × Kind)) (a : BVExpr.Assignment) :
    livePacket ((route op x y ks).eval a) := by
  induction ks with
  | nil => simp [route,livePacket]
  | cons item ks ih =>
    obtain ⟨tag,k⟩ := item
    rw [route,HeaderFacts.select_eq]
    split
    · exact aluLive k x y a
    · exact ih

theorem instruction_live (nx ny : Nat) (op sx sy : ByteExpr) (x y : Row) (a : BVExpr.Assignment) :
    livePacket ((instruction nx ny op sx sy x y).eval a) := by
  rw [instruction,HeaderFacts.select_eq];split
  · apply routedLive
  · simp [livePacket]

def circuit (nx ny : Nat) := Circuit.wordProgram (instruction nx ny (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

private def args (op sx sy : UInt8) (x y : BitVec Width) : BVExpr.Assignment :=
  .branch 3 (.branch 2 (.branch 1 (.leaf ⟨op.toBitVec⟩) (.leaf ⟨sx.toBitVec⟩)) (.leaf ⟨sy.toBitVec⟩))
    (.branch 4 (.leaf ⟨x⟩) (.leaf ⟨y⟩))

theorem body_eq (nx ny : Nat) (op sx sy : UInt8) (x y : BitVec Width)
    (hx : (read x).length ≤ nx) (hy : (read y).length ≤ ny) :
    let p := circuit nx ny
    (run p.body (p.input (args op sx sy x y))).map (packet ∘ p.read) =
      some (reference op sx sy (read x) (read y)) := by
  dsimp only
  rw [← Option.map_map,circuit,Circuit.wordProgram_eq,Option.map_some]
  apply congrArg some
  exact instruction_eq nx ny (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (args op sx sy x y) (fun _ _ => hx) (fun _ _ => hy)

def evaluate (nx ny : Nat) (op sx sy : UInt8) (x y : BitVec Width) :=
  packet ((circuit nx ny).compute (args op sx sy x y))

theorem evaluate_eq (nx ny : Nat) (op sx sy : UInt8) (x y : BitVec Width)
    (hx : (read x).length ≤ nx) (hy : (read y).length ≤ ny) :
    evaluate nx ny op sx sy x y = reference op sx sy (read x) (read y) := by
  rw [evaluate,circuit,Circuit.compute_eq]
  exact instruction_eq nx ny (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (args op sx sy x y) (fun _ _ => hx) (fun _ _ => hy)

def operate (op sx sy : UInt8) (x y : Bytes) :=
  if x.length ≤ 520 ∧ y.length ≤ 520 then
    evaluate x.length y.length op sx sy (fromFrame (BankProgram.encodeValue 520 x)) (fromFrame (BankProgram.encodeValue 520 y))
  else reference op sx sy x y

theorem operate_eq : operate = reference := by
  funext op sx sy x y
  unfold operate
  split <;> rename_i fit
  · rw [evaluate_eq,read_bank _ fit.1,read_bank _ fit.2]
    · rw [read_bank _ fit.1]; exact Nat.le_refl _
    · rw [read_bank _ fit.2]; exact Nat.le_refl _
  · rfl

@[csimp] private theorem operate_packed : operate = reference := operate_eq

end RegScript.NanoBase.ValueALU
