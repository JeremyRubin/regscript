import RegScript.CSourceReaderCore
import RegScript.CScanBase
import RegScript.Refinement

namespace RegScript.CSource.BaseScan
open Wire

private inductive VectorOp where
  | skipPrefix | readCount | skipCount

private def VectorOp.render : VectorOp → String
  | .skipPrefix => "rs_take(r, prefix, ((void *)0))"
  | .readCount => "rs_byte(r, &count)"
  | .skipCount => "rs_take(r, count, ((void *)0))"

private def renderVector (ops : List VectorOp) := [
  "static _Bool skip_vector(Reader *r, unsigned int prefix) {",
  "    uint8_t count;",
  "    return " ++ String.intercalate " && " (ops.map VectorOp.render) ++ ";", "}"]

private structure VectorBody (src : List String) where
  ops : List VectorOp
  source : src = renderVector ops

private def importedVector : VectorBody (cFunctionLines! "skip_vector") :=
  ⟨[.skipPrefix, .readCount, .skipCount], by decide +kernel⟩

inductive Arm where
  | vector (leading : Nat)
  | equal (literalTag : UInt8)

private def Arm.render : Arm → String
  | .vector leading => "skip_vector(r, " ++ toString leading ++ ")"
  | .equal tag => "rs_byte(r, &selector) && (selector != " ++ toString tag.toNat ++
    " || (rs_byte(r, &length) && rs_take(r, length, ((void *)0))))"

private abbrev Label := String × Nat
private abbrev Widths := List (Label × Nat)
private abbrev Cases := List (Label × Arm)

private def renderBase (fixed : Widths) (cases : Cases) := [
  "static Outcome scan_base(Reader *r, unsigned int op) {",
  "    static const uint8_t fixed[16] = {" ++ String.intercalate ", "
    (fixed.map fun (l,n) => "[" ++ l.1 ++ "] = " ++ toString n) ++ "};",
  "    uint8_t selector, length;", "    _Bool ok;", "    switch (op) {"] ++
  cases.flatMap (fun (l, arm) => ["      case " ++ l.1 ++ ":",
    "        ok = " ++ arm.render ++ ";", "        break;"]) ++
  ["      default:", "        ok = fixed[op] && rs_take(r, fixed[op], ((void *)0));",
   "        break;", "    }", "    return ok ? COMPLETE : INVALID;", "}"]

private structure BaseSwitch (src : List String) where
  fixed : Widths
  cases : Cases
  source : src = renderBase fixed cases

local macro "opLabel!" l:str : term => `(($l, cEnumValue! $l))

private def importedBase : BaseSwitch (cFunctionLines! "scan_base") :=
  ⟨[(opLabel! "OP_READ", 1), (opLabel! "OP_SLICE", 4), (opLabel! "OP_JOIN_BITS", 4),
    (opLabel! "OP_PATH", 5), (opLabel! "OP_DIGITS", 4), (opLabel! "OP_SUM_ABS", 3),
    (opLabel! "OP_SIGHASH", 1)],
   [(opLabel! "OP_HASH", .vector 1), (opLabel! "OP_JOIN", .vector 0),
    (opLabel! "OP_CHAIN", .vector 4), (opLabel! "OP_VERIFY_EQUAL", .equal 255)],
   by decide +kernel⟩

/-- Reader calls made by these functions only skip a span or read one byte.
A failed call terminates scanning of this input. -/
private structure Ops (σ : Type) where
  take : Nat → σ → Option σ
  byte : σ → Option (UInt8 × σ)

private def runVector (ops : Ops σ) (leading : Nat) :
    List VectorOp → Option UInt8 → σ → Option σ
  | [], _, r => some r
  | .skipPrefix :: more, count, r => (ops.take leading r).bind (runVector ops leading more count)
  | .readCount :: more, _, r => (ops.byte r).bind fun (n, next) => runVector ops leading more (some n) next
  | .skipCount :: more, some n, r => (ops.take n.toNat r).bind (runVector ops leading more (some n))
  | .skipCount :: _, none, _ => none

inductive Format where
  | fixed (n : Nat) | special (arm : Arm)

/-- Operand reads selected by the checked scan_base switch. -/
def selected (family : Nat) : Format :=
  match importedBase.cases.find? (fun (l,_) => l.2 == family) with
  | some (_,arm) => .special arm
  | none => .fixed (((importedBase.fixed.find? (fun (l,_) => l.2 == family)).map Prod.snd).getD 0)

private def exec (ops : Ops σ) (fmt : Format) (r : σ) : Option σ := do
  match fmt with
  | .fixed n => if n = 0 then none else ops.take n r
  | .special (.vector p) => runVector ops p importedVector.ops none r
  | .special (.equal tag) =>
    let (b, next) ← ops.byte r
    if b != tag then return next
    let (n, body) ← ops.byte next
    ops.take n.toNat body

private def sliceOps : Ops Bytes :=
  ⟨fun n bs => if n ≤ bs.length then some (bs.drop n) else none,
   fun | [] => none | x :: xs => some (x,xs)⟩

private def framed (bs : Bytes) (rest : Option Bytes) : Option Frame :=
  rest.map (fun xs => .op (bs.take (bs.length - xs.length)) xs)

private theorem framed_take (n : Nat) (bs : Bytes) :
    framed bs (sliceOps.take n bs) = fixed n bs := by
  by_cases enough : n ≤ bs.length
  · simp [framed, sliceOps, fixed, span, enough, Nat.min_eq_left enough,
      show bs.length - (bs.length - n) = n from by omega]
  · simp [framed, sliceOps, fixed, span, enough, Nat.min_eq_right (by omega : bs.length ≤ n),
      show bs.length ≠ n from by omega]

private theorem framed_vector (p : Nat) (bs : Bytes) :
    framed bs (exec sliceOps (.special (.vector p)) bs) = vector p bs := by
  unfold exec importedVector
  simp only [runVector, sliceOps, Option.bind_fun_some]
  by_cases enough : p < bs.length
  · have hp : p ≤ bs.length := by omega
    let b := bs[p]'enough
    have hit : bs[p]? = some b := List.getElem?_eq_getElem enough
    have rest : bs.drop p = b :: bs.drop (p+1) := List.drop_eq_getElem_cons enough
    simp only [hp, if_true, Option.bind_some, rest]
    rw [vector, hit]
    change framed bs (if b.toNat ≤ (bs.drop (p+1)).length then some _ else none) =
      fixed (p + 1 + b.toNat) bs
    rw [← framed_take]
    simp [sliceOps, show b.toNat ≤ bs.length - (p+1) ↔ p + 1 + b.toNat ≤ bs.length from by omega]
  · have miss := List.getElem?_eq_none (show bs.length ≤ p from by omega)
    by_cases hp : p ≤ bs.length
    · have eq : p = bs.length := by omega
      subst p
      simp [vector, framed]
    · simp [hp, vector, miss, framed]

private theorem framed_equal (bs : Bytes) :
    framed bs (exec sliceOps (.special (.equal 255)) bs) =
      (do let rhs :: tail := bs | none
          if rhs != 255 then fixed 1 bs else
            let n :: _ := tail | none
            fixed (2 + n.toNat) bs) := by
  cases bs with
  | nil => rfl
  | cons b tail =>
    by_cases ff : b = 255
    · subst b
      cases tail with
      | nil => rfl
      | cons n body =>
        change framed (255 :: n :: body) (sliceOps.take n.toNat body) = fixed (2+n.toNat) _
        rw [← framed_take]
        congr 1
        simp [sliceOps, show 2 + n.toNat = n.toNat + 1 + 1 from by omega]
    · simp [exec, sliceOps, framed, fixed, span, ff]

private def atomFormat : CScanBase.Atom → Format
  | .read | .sighash => .fixed 1
  | .hash => .special (.vector 1)
  | .slice | .joinBits | .digits => .fixed 4
  | .join => .special (.vector 0)
  | .path => .fixed 5
  | .sumAbs => .fixed 3
  | .equal => .special (.equal 255)
  | .chain => .special (.vector 4)

private theorem selected_atom (a : CScanBase.Atom) : selected a.family = atomFormat a := by
  cases a <;> rfl

/-- For every ordinary base header, all suffix bytes and all truncations,
the imported scanner determines the reference operand span and remainder. -/
private theorem suffix_eq (atom : CScanBase.Atom) (header : UInt8) (bs : Bytes)
    (family : header.toNat / 16 = atom.family) (ordinary : header ≠ 0xcf) :
    framed bs (exec sliceOps (selected atom.family) bs) = frame header bs := by
  rw [selected_atom]
  cases atom <;> simp only [CScanBase.Atom.family] at family
  all_goals first
    | simpa [atomFormat, frame, family] using framed_vector _ bs
    | (change framed bs (exec sliceOps (.special (.equal 255)) bs) = _
       rw [framed_equal]
       cases bs with
       | nil => simp [frame, family, ordinary]
       | cons x xs => cases xs <;> simp [frame, family, ordinary])
    | simpa [atomFormat, exec, frame, family] using framed_take _ bs

private abbrev Aligned (memory : Bytes) (max : Nat) (r : Reader) (bs : Bytes) :=
  r.Live memory max ∧ r.unread memory = bs

private def readerOps (memory : Bytes) : Ops Reader :=
  ⟨Reader.take?, Reader.byte? memory⟩

private theorem related {memory : Bytes} {max : Nat} {r : Reader} {bs : Bytes}
    (h : Aligned memory max r bs) (fmt : Format) :
    Option.Rel (Aligned memory max) (exec (readerOps memory) fmt r) (exec sliceOps fmt bs) := by
  have take {s : Reader} {x : Bytes} (n : Nat) (aligned : Aligned memory max s x) :
      Option.Rel (Aligned memory max) ((readerOps memory).take n s) (sliceOps.take n x) := by
    rcases aligned with ⟨live, rfl⟩
    exact Reader.take_spec n live
  have byte {s : Reader} {x : Bytes} (aligned : Aligned memory max s x) :
      Option.Rel (fun (v : UInt8 × Reader) (w : UInt8 × Bytes) =>
        v.1 = w.1 ∧ Aligned memory max v.2 w.2) ((readerOps memory).byte s) (sliceOps.byte x) := by
    rcases aligned with ⟨live, rfl⟩
    exact Reader.byte_spec live
  cases fmt with
  | fixed n =>
    by_cases z : n = 0
    · simp [exec,z]
    · simpa [exec,z] using take n h
  | special arm =>
    cases arm with
    | vector p =>
      simp only [exec, importedVector, runVector, Option.bind_fun_some]
      apply Refinement.bind_related (take p h)
      intro s x hx
      apply Refinement.bind_related (byte hx)
      rintro ⟨n,s'⟩ ⟨m,x'⟩ ⟨eq,next⟩
      cases eq
      exact take _ next
    | equal tag =>
      unfold exec
      apply Refinement.bind_related (byte h)
      rintro ⟨v,s⟩ ⟨w,x⟩ ⟨eq,next⟩
      cases eq
      by_cases test : v != tag
      · simp only [test, ↓reduceIte, pure]
        exact .some next
      · simp only [test, Bool.false_eq_true, ↓reduceIte]
        apply Refinement.bind_related (byte next)
        rintro ⟨n,s'⟩ ⟨m,x'⟩ ⟨eq,next'⟩
        cases eq
        exact take _ next'

/-- Run the two imported C declarations using the production byte and span
reader projections. The high nibble is the switch selector passed by walk_header. -/
def scanBase (header : UInt8) (memory : Bytes) (r : Reader) : Option Reader :=
  exec (readerOps memory) (selected (header.toNat / 16)) r

private theorem unread_map {memory : Bytes} {max : Nat} {x : Option Reader} {y : Option Bytes}
    (same : Option.Rel (Aligned memory max) x y) : x.map (Reader.unread · memory) = y := by
  cases same with
  | none => rfl
  | some rel => exact congrArg some rel.2

/-- Package a successful reader position as the decoded operand span. -/
def scanBaseFrame (header : UInt8) (memory : Bytes) (r : Reader) : Option Frame :=
  framed (r.unread memory) ((scanBase header memory r).map (Reader.unread · memory))

/-- Success exposes the exact operand bytes and unread remainder; a truncated
read gives no frame. The result handles every ordinary base family over any
live, size_t-bounded window in immutable program memory. -/
theorem scanBase_frame {memory : Bytes} {max : Nat} {r : Reader} (live : r.Live memory max)
    (atom : CScanBase.Atom) (header : UInt8)
    (family : header.toNat / 16 = atom.family) (ordinary : header ≠ 0xcf) :
    scanBaseFrame header memory r = frame header (r.unread memory) := by
  unfold scanBaseFrame
  rw [← suffix_eq atom header _ family ordinary]
  apply congrArg (framed _)
  unfold scanBase
  rw [family]
  have agree := related (h := (show Aligned memory max r (r.unread memory) from ⟨live, rfl⟩))
    (selected atom.family)
  exact unread_map agree

/-- The remaining in-range table indexes are zero-initialized and are rejected
by scan_base. The enclosing header dispatcher handles these families itself. -/
theorem scanBase_unassigned (header : UInt8) (memory : Bytes) (r : Reader)
    (unassigned : header.toNat / 16 ∈ [2, 5, 8, 11, 15]) : scanBase header memory r = none := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at unassigned
  rcases unassigned with h | h | h | h | h <;> rw [scanBase, h] <;> rfl

end RegScript.CSource.BaseScan
