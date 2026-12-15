import RegScript.NanoHeaderFacts
import RegScript.NanoShaPadding

namespace RegScript.NanoBase.SizedHeader
open Std.Tactic.BVDecide ShaMessage CompiledMerkle SizedSha

/-- A header examines the first byte, at most four ULEB digits and
whether one additional directory byte is present. -/
private theorem prefix_suffices (xs : List ByteExpr) :
    HeaderFacts.expression (xs.take 6) = HeaderFacts.expression xs := by
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨u, _ | ⟨v, vs⟩⟩⟩⟩⟩⟩ <;> rfl

private def selectPrefix (xs : List ByteExpr) (len : Length) : Nat → BVExpr 37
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

/-- Directory starts immediately after the header and its optional
canonical ULEB. The offset is in bytes from the selected program. -/
def cursor (h : BVExpr 37) : Length :=
  HeaderFacts.select (.extract 35 1 h) (width (.append (.const 0#4) (.extract 0 28 h) rfl)) (.const 1)

private def consumed (h : Compute.Header) : Nat :=
  1+(h.declared.map (fun n => (Compute.uleb n).length)).getD 0

private theorem tail_eq (wire : List Compute.Byte) (h : Compute.Header) (tail : List Compute.Byte)
    (ok : Compute.readHeader wire = some (h,tail)) :
    wire.drop (consumed h) = tail ∧ ∀ n ∈ h.declared, n≤Compute.blockLimit := by
  cases wire with
  | nil => contradiction
  | cons b bs =>
    simp only [Compute.readHeader] at ok
    split at ok
    · contradiction
    split at ok
    · split at ok
      · contradiction
      · cases ok; simp [consumed]
    · cases read : Compute.readUleb 4 bs with
      | none => simp [read] at ok
      | some val =>
        obtain ⟨n,rem⟩ := val
        simp only [read,bind,Option.bind_some] at ok
        split at ok
        · contradiction
        · rename_i kept
          cases ok
          have canon := Compute.read_canonical read
          subst bs
          have room : n ≤ Compute.blockLimit := by
            by_cases over : n > Compute.blockLimit
            · simp [over] at kept
            · omega
          simp [consumed,room]
          rw [Nat.add_comm, List.drop_succ_cons,List.drop_left]

private theorem cursor_eq (h : BVExpr 37) (a : BVExpr.Assignment) (hdr : Compute.Header)
    (ok : HeaderFacts.decode (h.eval a) = some hdr) (bound : ∀ n ∈ hdr.declared, n≤Compute.blockLimit) :
    ((cursor h).eval a).toNat = consumed hdr := by
  unfold HeaderFacts.decode at ok
  split at ok
  · cases ok
    let amount : Length := .append (.const 0#4) (.extract 0 28 h) rfl
    have amount_eq : (amount.eval a).toNat = ((h.eval a).extractLsb' 0 28).toNat := by
      change (0#4 ++ ((h.eval a).extractLsb' 0 28)).toNat = _
      rw [BitVec.toNat_append]
      simp
    have bit : flag a (.extract 35 1 h) = (h.eval a).getLsbD 35 := by simp [flag]
    unfold cursor
    rw [HeaderFacts.select_eq,bit]
    change (if (h.eval a).getLsbD 35 then (width amount).eval a else _).toNat = _
    cases marked : (h.eval a).getLsbD 35
    · simp [consumed]
    · have limit : (amount.eval a).toNat ≤ Compute.blockLimit := by
        rw [amount_eq]
        apply bound
        simp [marked]
      simpa [marked,consumed,amount_eq] using width_eq amount a limit
  · contradiction

/-- On success the 37 header bits and 32 cursor bits fully recover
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
    obtain ⟨rest,bound⟩ := tail_eq wire hdr tail scan
    have off := cursor_eq h a hdr hh bound
    change (HeaderFacts.decode (h.eval a)).map (fun hdr => (hdr,wire.drop ((cursor h).eval a).toNat)) = Compute.readHeader wire
    simp only [hh,scan,Option.map_some,off,rest]

end RegScript.NanoBase.SizedHeader
