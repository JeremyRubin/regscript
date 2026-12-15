import RegScript.NanoSchnorr
import RegScript.NanoInputFields
import RegScript.SLHFields

namespace RegScript.NanoBase.CurveSignature
open Std.Tactic.BVDecide ShaMessage VM VM.Schnorr SchnorrCircuit

/-- One carry bit suffices for p+1. The floor fits the small constants
in the projective point formulas, including an empty explicit domain. -/
private def width (bytes : Nat) := max 4 (8*bytes+1)
private def read (w : Nat) (xs : List ByteExpr) : Word w :=
  xs.foldl (fun acc x => .bin (.bin acc .mul (.const 256)) .add (.extract 0 w x)) (.const 0)

private theorem read_eq (w : Nat) (xs : List ByteExpr) (a : BVExpr.Assignment) :
    ((read w xs).eval a) = BitVec.ofNat w (fromBytes (xs.map (byte a))) := by
  let step := fun (acc : Word w) (x : ByteExpr) => BVExpr.bin (.bin acc .mul (.const 256)) .add (.extract 0 w x)
  have loop (ys : List ByteExpr) (acc : Word w) (n : Nat) (h : acc.eval a = BitVec.ofNat w n) :
      ((ys.foldl step acc).eval a) = BitVec.ofNat w (ys.foldl (fun t x => t*256+(byte a x).toNat) n) := by
    induction ys generalizing acc n with
    | nil => exact h
    | cons y ys ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [step,BVExpr.eval_bin,BVBinOp.eval_add,BVBinOp.eval_mul,BVExpr.eval_const,BVExpr.eval_extract,h,
        BitVec.ofNat_add,BitVec.ofNat_mul]
      rfl
  simpa only [read,fromBytes,List.foldl_map,Function.comp_def] using loop xs (.const 0) 0 (by rfl)

private theorem capacity (bytes : Nat) (xs : Bytes) (h : xs.length ≤ bytes) :
    fromBytes xs + 1 < 2^(width bytes) := by
  have b := VM.unsigned_lt xs
  change fromBytes xs < 256^xs.length at b
  rw [show 256 = 2^8 from rfl,← Nat.pow_mul] at b
  have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 8 h)
  have ext : 2^(8*bytes+1) ≤ 2^(width bytes) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)
  rw [Nat.pow_succ] at ext
  omega

private theorem number (xs : List ByteExpr) (a : BVExpr.Assignment) (bytes : Nat)
    (h : xs.length ≤ bytes) : Field.nat a (read (width bytes) xs) = fromBytes (xs.map (byte a)) := by
  have small := capacity bytes (xs.map (byte a)) (by simpa using h)
  rw [Field.nat,read_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

private def tagged (t : String) (payload : List ByteExpr) :=
  let tag := (Hash.sha256 t.toUTF8.data.toList).map literal
  digestExpr (tag ++ tag ++ payload)

private theorem tagged_eq (t : String) (xs : List ByteExpr) (a : BVExpr.Assignment) :
    (tagged t xs).map (byte a) = taggedHash Hash.sha256 t (xs.map (byte a)) := by
  rw [tagged,digestExpr_eq,taggedHash]
  simp [literal,byte,List.map_map,Function.comp_def]

private def challengeBytes (n : Nat) (xs : List ByteExpr) :=
  let first := tagged "BIP0340/challenge" xs
  let extra := (List.range ((n-1)/32)).flatMap fun i =>
    tagged "RegisterScript/BIP340SCHNORR/expand" (literal (i+1).toUInt8 :: xs)
  (first ++ extra).take n

private theorem challenge_eq (n : Nat) (xs : List ByteExpr) (a : BVExpr.Assignment) :
    Field.nat a (read (width n) (challengeBytes n xs)) =
      challenge Hash.sha256 n (xs.map (byte a)) := by
  rw [number (challengeBytes n xs) a n (by unfold challengeBytes; apply List.length_take_le)]
  simp [challengeBytes,challenge,List.map_take,List.map_flatMap,tagged_eq,byte,literal]

inductive Shape
  | named (id : Fin 2)
  | explicit (width : Nat)

def shape : Domain → Shape
  | .named id => .named id
  | .explicit w _ => .explicit w

def bytes : Shape → Nat
  | .named id => (parameters (.named id)).width
  | .explicit n => n

private def numeric (c : Parameters) (i : Fin 6) : Nat := (#v[c.p,c.a,c.b,c.gx,c.gy,c.n])[i]

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 4096 in
private theorem named_bound : ∀ (id : Fin 2) (i : Fin 6),
    numeric (parameters (.named id)) i + 1 < 2^(width (bytes (.named id))) := by decide

private def coefficients (sh : Shape) (raw : List ByteExpr) (i : Fin 6) : Word (width (bytes sh)) :=
  match sh with
  | .named id => .const (BitVec.ofNat _ (numeric (parameters (.named id)) i))
  | .explicit n => read (width n) ((raw.drop (i.val*n)).take n)

private def raw : Domain → Bytes
  | .named _ => []
  | .explicit _ f => f

private theorem coef_eq (d : Domain) (xs : List ByteExpr) (a : BVExpr.Assignment) (hx : xs.map (byte a) = raw d)
    (i : Fin 6) : Field.nat a (coefficients (shape d) xs i) = numeric (parameters d) i := by
  cases d with
  | named id =>
    exact Nat.mod_eq_of_lt (Nat.lt_of_succ_lt (named_bound id i))
  | explicit n f =>
    change Field.nat a (read (width n) ((xs.drop (i.val*n)).take n)) = _
    rw [number ((xs.drop (i.val*n)).take n) a n (List.length_take_le ..),List.map_take,List.map_drop,hx]
    rcases i with ⟨k,hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _+6 => omega

private theorem modulus_bound (dom : Domain) :
    (parameters dom).p+1 < 2^(width (bytes (shape dom))) := by
  cases dom with
  | named id => exact named_bound id 0
  | explicit n raw => apply capacity n (raw.drop (0*n) |>.take n) (List.length_take_le ..)

private def expression (sh : Shape) (fields pk sig msg : List ByteExpr) : BVLogicalExpr :=
  let n := bytes sh
  if pk.length != n || sig.length != 2*n || msg.length != 32 then .const false else
    let params := coefficients sh fields
    let r := sig.take n
    let w := width n
    check ⟨params 0,params 1,params 2,params 3,params 4,params 5,
      read w pk,read w r,read w (sig.drop n),read w (challengeBytes n (r++pk++msg))⟩

private theorem expression_eq (dom : Domain) (fields pk sig msg : List ByteExpr) (a : BVExpr.Assignment)
    (binds : fields.map (byte a) = raw dom) :
    (expression (shape dom) fields pk sig msg).eval a =
      VM.Schnorr.verify Hash.sha256 dom (pk.map (byte a)) (sig.map (byte a)) (msg.map (byte a)) := by
  let n := bytes (shape dom)
  have wn : (parameters dom).width = n := by cases dom <;> rfl
  let c := parameters dom
  have lookup := coef_eq dom fields a binds
  unfold expression VM.Schnorr.verify VM.Schnorr.verifyWith verifyUsing
  simp only [List.length_map,wn]
  split
  · rfl
  · rename_i sizes
    have ok : pk.length = n ∧ sig.length = 2*n ∧ msg.length = 32 := by simpa [n,Bool.or_assoc] using sizes
    let params := coefficients (shape dom) fields
    let r := sig.take n
    let words : Words (width n) := ⟨params 0,params 1,params 2,params 3,params 4,params 5,
      read _ pk,read _ r,read _ (sig.drop n),read _ (challengeBytes n (r++pk++msg))⟩
    have hw : 8 < 2^(width n) := Nat.lt_of_lt_of_le (by decide : 8 < 2^4)
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
    have cap : Field.nat a words.p+1 < 2^(width n) := by
      rw [show words.p = params 0 from rfl, show Field.nat a (params 0) = c.p from lookup 0]
      exact modulus_bound dom
    change (check words).eval a = _
    rw [check_eq _ _ hw (by unfold width; omega) cap]
    have pkNum := number pk a n (by omega)
    have rNum := number r a n (List.length_take_le ..)
    have sNum := number (sig.drop n) a n (by simp; omega)
    have dig := challenge_eq n (r++pk++msg) a
    simp only [words,Words.params,params,lookup,pkNum,rNum,sNum,dig,List.map_append,List.map_drop,r,List.map_take]
    rfl

private def slots (d : Domain) (pk sig msg : Bytes) : Fin 4 → Bytes := fun i =>
  (#v[raw d,pk,sig,msg])[i]

def predicate (sh : Shape) (sizes : Fin 4 → Nat) :=
  let f := InputFields.field sizes
  expression sh (f 0) (f 1) (f 2) (f 3)

def verify (d : Domain) (pk sig msg : Bytes) :=
  let inputs := slots d pk sig msg
  Circuit.predicate (predicate (shape d) (fun i => (inputs i).length))
    (assignment (InputFields.bytes inputs))

theorem verify_eq : verify = VM.Schnorr.verify Hash.sha256 := by
  funext d pk sig msg
  let is := slots d pk sig msg
  let sz := fun i => (is i).length
  let a := assignment (InputFields.bytes is)
  have rawField (i : Fin 4) : (InputFields.field sz i).map (byte a) = is i := InputFields.field_eq is i
  rw [verify,Circuit.predicate_eq]
  change (expression (shape d) _ _ _ _).eval a = _
  rw [expression_eq _ _ _ _ _ _ (rawField 0), rawField 1, rawField 2, rawField 3]
  rfl

/-- The body depends on the domain kind and field extents. Every explicit
domain byte, key, signature and message byte is read from an input pin. -/
def body (sh : Shape) (sizes : Fin 4 → Nat) := Circuit.compile (predicate sh sizes).bitblast.aig

theorem body_eq (d : Domain) (pk sig msg : Bytes) :
    let vs := slots d pk sig msg
    let sz := fun i => (vs i).length
    let g := (predicate (shape d) sz).bitblast
    let a := assignment (InputFields.bytes vs)
    (run (body (shape d) sz) (Circuit.inputs g.aig a.toAIGAssignment)).map (fun f => f (Circuit.result g.aig g.ref)) =
      some (VM.Schnorr.verify Hash.sha256 d pk sig msg) := by
  let vs := slots d pk sig msg
  let pred := predicate (shape d) (fun i => (vs i).length)
  let a := assignment (InputFields.bytes vs)
  have exactBits := Circuit.bitblast_eq pred a
  change _ = some (pred.eval a) at exactBits
  rw [← Circuit.predicate_eq] at exactBits
  exact exactBits.trans (congrArg some (congrFun (congrFun (congrFun (congrFun verify_eq d) pk) sig) msg))

end RegScript.NanoBase.CurveSignature
