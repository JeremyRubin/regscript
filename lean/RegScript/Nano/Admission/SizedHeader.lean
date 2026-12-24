import RegScript.Nano.Admission.HeaderFacts
import RegScript.Nano.Hashing.ShaPadding

namespace RegScript.NanoBase.SizedHeader
open Std.Tactic.BVDecide ShaMessage CompiledMerkle SizedSha

/-- A header examines the first byte, at most four ULEB digits and
the optional routine count. -/
theorem prefix_suffices (xs : List ByteExpr) :
    HeaderFacts.expression (xs.take 6) = HeaderFacts.expression xs := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨u, _ | ⟨v, vs⟩⟩⟩⟩⟩⟩ <;> rfl

private def selectPrefix (xs : List ByteExpr) (len : Length) : Nat → BVExpr 45
  | 0 => HeaderFacts.expression []
  | k+1 => HeaderFacts.select (atLeast (k+1) len) (HeaderFacts.expression (xs.take (k+1)))
      (selectPrefix xs len k)

private theorem selectPrefix_eq (xs : List ByteExpr) (len : Length) (k : Nat) (a : BVExpr.Assignment) :
    ((selectPrefix xs len k).eval a) = (HeaderFacts.expression (xs.take (min k (len.eval a).toNat))).eval a := by
  induction k with
  | zero => simp [selectPrefix]
  | succ k ih =>
    simp only [selectPrefix,HeaderFacts.select_eq,atLeast_eq,decide_eq_true_eq]
    split
    · rename_i h; rw [Nat.min_eq_left h]
    · rename_i h
      rwa [Nat.min_eq_right (by omega),← Nat.min_eq_right (a:=k) (b:=(len.eval a).toNat) (by omega)]

def header (xs : List ByteExpr) (len : Length) := selectPrefix xs len 6

theorem header_eq (xs : List ByteExpr) (len : Length) (a : BVExpr.Assignment) :
    HeaderFacts.decode ((header xs len).eval a) =
      (Compute.readHeader ((xs.map fun x => (byte a x).toFin).take (len.eval a).toNat)).map Prod.fst := by
  rw [header,selectPrefix_eq,← List.take_take,prefix_suffices,HeaderFacts.expression_eq,List.map_take]

private def width (amount : Length) : Length :=
  HeaderFacts.select (atLeast 2097152 amount) (.const 5)
    (HeaderFacts.select (atLeast 16384 amount) (.const 4)
      (HeaderFacts.select (atLeast 128 amount) (.const 3) (.const 2)))

private theorem width_eq (v : Length) (a : BVExpr.Assignment) (ok : (v.eval a).toNat ≤ Compute.blockLimit) :
    ((width v).eval a).toNat = 1+(Compute.uleb (v.eval a).toNat).length := by
  let n := (v.eval a).toNat
  change ((width v).eval a).toNat = 1+(Compute.uleb n).length
  simp only [width,HeaderFacts.select_eq,atLeast_eq,decide_eq_true_eq]
  change (if 2097152 ≤ n then 5#32 else if 16384 ≤ n then 4#32 else if 128 ≤ n then 3#32 else 2#32).toNat = _
  change n ≤ 4000000 at ok
  by_cases one : n<128
  · rw [Compute.uleb,dif_pos one]
    simp [Nat.not_le_of_gt one, show ¬ 16384 ≤ n by omega, show ¬2097152 ≤ n by omega]
  · rw [Compute.uleb,dif_neg one,Compute.uleb]
    by_cases two : n/128<128
    · rw [dif_pos two]
      simp [show ¬16384≤n by omega, show ¬2097152≤n by omega,Nat.le_of_not_lt one]
    · rw [dif_neg two,Compute.uleb]
      by_cases three : n/128/128<128
      · rw [dif_pos three]
        simp [show 16384≤n by omega,show ¬2097152≤n by omega]
      · rw [dif_neg three,Compute.uleb,dif_pos (by omega)]
        simp [show 2097152≤n by omega]

private def baseCursor (h : BVExpr 45) : Length :=
  HeaderFacts.select (.extract 35 1 h) (width (.append (.const 0#4) (.extract 0 28 h) rfl)) (.const 1)

private def extra (h : Compute.Header) :=
  if h.banks ≥ 8 ∨ h.routines ≥ 8 ∨ (h.banks ≥ 7 ∧ h.routines ≥ 7) then 1 else 0

private def base (h : Compute.Header) : Nat :=
  1+(h.declared.map (fun n => (Compute.uleb n).length)).getD 0

def consumed (h : Compute.Header) := base h + extra h

private theorem counts_drop {code : Nat} {declared : Option Nat} {wire tail : List Compute.Byte}
    {h : Compute.Header} (ok : Compute.readCounts code declared wire = some (h,tail)) :
    wire.drop (extra h) = tail ∧ h.declared = declared ∧ wire.length = extra h + tail.length := by
  unfold Compute.readCounts at ok
  split at ok
  · cases ok
    simp only [extra]
    split
    · omega
    · simp
  · cases wire with
    | nil => contradiction
    | cons n rest =>
      simp [guard,failure] at ok
      split at ok
      · obtain ⟨rfl,rfl⟩ := ok
        simp only [extra]
        split
        · simp [Nat.add_comm]
        · omega
      · contradiction

theorem tail_eq (wire : List Compute.Byte) (h : Compute.Header) (tail : List Compute.Byte)
    (ok : Compute.readHeader wire = some (h,tail)) :
    wire.drop (consumed h) = tail ∧ wire.length = consumed h + tail.length := by
  cases wire with
  | nil => contradiction
  | cons b bs =>
    simp only [Compute.readHeader] at ok
    split at ok
    · obtain ⟨drop,decl,size⟩ := counts_drop ok
      simp [consumed,base,decl,Nat.add_comm 1,drop,size,Nat.add_assoc]
    · simp only [bind,Option.bind_eq_some_iff] at ok
      obtain ⟨⟨n,rest⟩,read,ok⟩ := ok
      split at ok
      · contradiction
      · obtain ⟨drop,decl,size⟩ := counts_drop ok
        have canon := Compute.read_canonical read
        subst bs
        simp only [consumed,base,decl,Option.map_some,Option.getD_some]
        constructor
        · rw [← List.drop_drop,Nat.add_comm 1,List.drop_succ_cons,List.drop_left,drop]
        · simp at size; simp only [List.length_cons,List.length_append]; omega

private theorem baseCursor_eq (h : BVExpr 45) (a : BVExpr.Assignment) (hdr : Compute.Header)
    (ok : HeaderFacts.decode (h.eval a) = some hdr) (bound : ∀ n ∈ hdr.declared, n≤Compute.blockLimit) :
    ((baseCursor h).eval a).toNat = base hdr := by
  unfold HeaderFacts.decode at ok
  split at ok
  · cases ok
    let amount : Length := .append (.const 0#4) (.extract 0 28 h) rfl
    have amount_eq : (amount.eval a).toNat = ((h.eval a).extractLsb' 0 28).toNat := by
      change (0#4 ++ ((h.eval a).extractLsb' 0 28)).toNat = _
      rw [BitVec.toNat_append]
      simp
    have bit : flag a (.extract 35 1 h) = (h.eval a).getLsbD 35 := by simp [flag]
    unfold baseCursor
    rw [HeaderFacts.select_eq,bit]
    change (if (h.eval a).getLsbD 35 then (width amount).eval a else _).toNat = _
    cases marked : (h.eval a).getLsbD 35
    · simp [base]
    · have limit : (amount.eval a).toNat ≤ Compute.blockLimit := by
        rw [amount_eq]
        apply bound
        simp [marked]
      simpa [marked,base,amount_eq] using width_eq amount a limit
  · contradiction

private def extraWidth (h : BVExpr 45) : Length :=
  let b : Length := .append (.const 0#25) (.extract 28 7 h) rfl
  let n : Length := .append (.const 0#24) (.extract 37 8 h) rfl
  HeaderFacts.select (atLeast 8 b) (.const 1) (HeaderFacts.select (atLeast 8 n) (.const 1)
    (HeaderFacts.select (band (atLeast 7 b) (atLeast 7 n)) (.const 1) (.const 0)))

def cursor (h : BVExpr 45) : Length := .bin (baseCursor h) .add (extraWidth h)

private theorem extraWidth_eq (h : BVExpr 45) (a : BVExpr.Assignment) (hdr : Compute.Header)
    (ok : HeaderFacts.decode (h.eval a) = some hdr) :
    ((extraWidth h).eval a).toNat = extra hdr := by
  unfold HeaderFacts.decode at ok
  split at ok
  · cases ok
    simp only [extraWidth,HeaderFacts.select_eq,atLeast_eq,band_eq,Bool.and_eq_true,
      decide_eq_true_eq,extra]
    simp
    have bz (v : BitVec 7) : (0#25 ++ v).toNat = v.toNat := by rw [BitVec.toNat_append]; simp
    have nz (v : BitVec 8) : (0#24 ++ v).toNat = v.toNat := by rw [BitVec.toNat_append]; simp
    simp only [bz,nz]
    simp
    (repeat' split) <;> first | rfl | omega
  · contradiction

theorem cursor_eq (h : BVExpr 45) (a : BVExpr.Assignment) (hdr : Compute.Header)
    (ok : HeaderFacts.decode (h.eval a) = some hdr) (bound : ∀ n ∈ hdr.declared, n≤Compute.blockLimit) :
    ((cursor h).eval a).toNat = consumed hdr := by
  have small : ((baseCursor h).eval a).toNat ≤ 5 := by
    simp only [baseCursor,width,HeaderFacts.select_eq]
    (repeat' split) <;> simp
  rw [cursor,BVExpr.eval_bin,BVBinOp.eval_add,BitVec.toNat_add,
    baseCursor_eq h a hdr ok bound,extraWidth_eq h a hdr ok]
  rw [baseCursor_eq h a hdr ok bound] at small
  apply Nat.mod_eq_of_lt
  unfold extra
  split <;> omega

/-- On success the 45 header bits and 32 cursor bits fully recover
the release parser's header and untouched directory suffix. -/
theorem decode_eq (xs : List ByteExpr) (len : Length) (a : BVExpr.Assignment) :
    let wire := (xs.map fun x => (byte a x).toFin).take (len.eval a).toNat
    let h := header xs len
    (HeaderFacts.decode (h.eval a)).map (fun hdr => (hdr,wire.drop ((cursor h).eval a).toNat)) =
      Compute.readHeader wire := by
  let wire := (xs.map fun x => (byte a x).toFin).take (len.eval a).toNat
  let h := header xs len
  have hh : HeaderFacts.decode (h.eval a) = (Compute.readHeader wire).map Prod.fst := header_eq ..
  cases scan : Compute.readHeader wire with
  | none => simp [scan] at hh; change (HeaderFacts.decode (h.eval a)).map _ = _; rw [hh]; exact scan.symm
  | some pair =>
    obtain ⟨hdr,tail⟩ := pair
    simp only [scan,Option.map_some] at hh
    obtain ⟨rest,_⟩ := tail_eq wire hdr tail scan
    have off := cursor_eq h a hdr hh (Compute.header_valid scan).2.2.1
    change (HeaderFacts.decode (h.eval a)).map (fun hdr => (hdr,wire.drop ((cursor h).eval a).toNat)) = Compute.readHeader wire
    simp only [hh,scan,Option.map_some,off,rest]

end RegScript.NanoBase.SizedHeader
