import RegScript.CSource.Header.BaseSwitch
import RegScript.CSource.Clang.Import
import RegScript.Verifier.Source.Walk
import RegScript.CSourceReaderCore
import RegScript.CScanBase
import RegScript.Refinement

namespace RegScript.CSource.BaseScan
open Wire

open RestrictedC.Verifier.Walk (importedSkipVector importedScanBase)

def code : String → Option Nat
  | "OP_HASH" => some (cEnumValue! "OP_HASH")
  | "OP_JOIN" => some (cEnumValue! "OP_JOIN")
  | "OP_CHAIN" => some (cEnumValue! "OP_CHAIN")
  | "OP_VERIFY_EQUAL" => some (cEnumValue! "OP_VERIFY_EQUAL")
  | _ => none

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Compute the typed bodies once. The two round trips below check
both proposals against the generator through the kernel parser. -/
private def bodies : Option RestrictedC.Verifier.Program × Option RestrictedC.Verifier.Program := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (Lean.toExpr (Clang.read importedSkipVector,Clang.read importedScanBase))

def vectorOps := (bodies.1.bind decodeVector).get (by rfl)
def program := (bodies.2.bind (decode code)).get (by rfl)

theorem vector_round_trip :
    (Clang.read (RestrictedC.Verifier.Walk.skipVector.tree false)).bind decodeVector = some vectorOps := by
  rw [← RestrictedC.Verifier.Walk.skip_vector_source,show Clang.read importedSkipVector = bodies.1 by rfl]
  exact (Option.some_get _).symm

theorem round_trip :
    (Clang.read (RestrictedC.Verifier.Walk.scanBase.tree false)).bind (decode code) = some program := by
  rw [← RestrictedC.Verifier.Walk.scan_base_source,show Clang.read importedScanBase = bodies.2 by rfl]
  exact (Option.some_get _).symm

theorem widths : program.widths = [1,0,0,4,4,0,0,5,0,4,3,0,0,1,0,0] := by rfl

theorem vector_order : vectorOps = [.skipPrefix,.readCount,.skipCount] := by rfl

theorem table_bound (header : UInt8) : header.toNat / 16 < program.widths.length := by
  rw [widths]
  change header.toNat / 16 < 16
  have := header.toNat_lt
  omega

theorem result_eq (ok : Bool) : program.result ok = if ok then .complete else .invalid := by rfl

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

/-- Operand reads selected by the checked scan_base switch. -/
def selected (family : Nat) : Format := program.select family

private def exec (steps : List VectorOp) (ops : Ops σ) (fmt : Format) (r : σ) : Option σ := do
  match fmt with
  | .fixed n => if n = 0 then none else ops.take n r
  | .special (.vector p) => runVector ops p steps none r
  | .special (.equal tag) =>
    let (b, next) ← ops.byte r
    if b != tag then return next
    let (n, body) ← ops.byte next
    ops.take n.toNat body

def skip (n : Nat) (bs : Bytes) := if n ≤ bs.length then some (bs.drop n) else none

private def sliceOps : Ops Bytes :=
  ⟨skip,
   fun | [] => none | x :: xs => some (x,xs)⟩

/-- The suffix returned by the imported switch using a byte list as its reader. -/
def suffix (fmt : Format) (bs : Bytes) := exec vectorOps sliceOps fmt bs

def counted : Bytes → Option Bytes
  | [] => none
  | n :: bs => skip n.toNat bs

theorem suffix_fixed (n : Nat) (bs : Bytes) :
    suffix (.fixed n) bs = if n = 0 then none else skip n bs := rfl

theorem suffix_vector (p : Nat) (bs : Bytes) :
    suffix (.special (.vector p)) bs = (skip p bs).bind counted := by
  unfold suffix exec
  rw [vector_order]
  simp only [runVector, Option.bind_fun_some]
  apply congrArg (Option.bind (skip p bs))
  funext rest
  cases rest <;> rfl

theorem suffix_equal (tag : UInt8) (bs : Bytes) :
    suffix (.special (.equal tag)) bs =
      match bs with
      | [] => none
      | b :: rest => if b = tag then counted rest else some rest := by
  cases bs with
  | nil => rfl
  | cons b rest =>
    cases rest <;> by_cases eq : b = tag <;>
      simp [suffix, exec, sliceOps, eq, counted, skip]

def framed (bs : Bytes) (rest : Option Bytes) : Option Frame :=
  rest.map (fun xs => .op (bs.take (bs.length - xs.length)) xs)

private theorem framed_take (n : Nat) (bs : Bytes) :
    framed bs (sliceOps.take n bs) = fixed n bs := by
  by_cases enough : n ≤ bs.length
  · simp [framed, sliceOps, skip, fixed, span, enough, Nat.min_eq_left enough,
      show bs.length - (bs.length - n) = n from by omega]
  · simp [framed, sliceOps, skip, fixed, span, enough, Nat.min_eq_right (by omega : bs.length ≤ n),
      show bs.length ≠ n from by omega]

private theorem framed_vector (p : Nat) (bs : Bytes) :
    framed bs (exec vectorOps sliceOps (.special (.vector p)) bs) = vector p bs := by
  unfold exec
  rw [vector_order]
  simp only [runVector, sliceOps, skip, Option.bind_fun_some]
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
    simp [sliceOps, skip, show b.toNat ≤ bs.length - (p+1) ↔ p + 1 + b.toNat ≤ bs.length from by omega]
  · have miss := List.getElem?_eq_none (show bs.length ≤ p from by omega)
    by_cases hp : p ≤ bs.length
    · have eq : p = bs.length := by omega
      subst p
      simp [vector, framed]
    · simp [hp, vector, miss, framed]

private theorem framed_equal (bs : Bytes) :
    framed bs (exec vectorOps sliceOps (.special (.equal 255)) bs) =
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
        simp [sliceOps, skip, show 2 + n.toNat = n.toNat + 1 + 1 from by omega]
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
theorem suffix_eq (atom : CScanBase.Atom) (header : UInt8) (bs : Bytes)
    (family : header.toNat / 16 = atom.family) (ordinary : header ≠ 0xcf) :
    framed bs (suffix (selected atom.family) bs) = frame header bs := by
  rw [suffix, selected_atom]
  cases atom <;> simp only [CScanBase.Atom.family] at family
  all_goals first
    | simpa [atomFormat, frame, family] using framed_vector _ bs
    | (change framed bs (exec vectorOps sliceOps (.special (.equal 255)) bs) = _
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
    Option.Rel (Aligned memory max) (exec vectorOps (readerOps memory) fmt r) (exec vectorOps sliceOps fmt bs) := by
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
      simp only [exec, vector_order, runVector, Option.bind_fun_some]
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
  exec vectorOps (readerOps memory) (selected (header.toNat / 16)) r

private theorem unread_map {memory : Bytes} {max : Nat} {x : Option Reader} {y : Option Bytes}
    (same : Option.Rel (Aligned memory max) x y) : x.map (Reader.unread · memory) = y := by
  cases same with
  | none => rfl
  | some rel => exact congrArg some rel.2

/-- Package a successful reader position as the decoded operand span. -/
def scanBaseFrame (header : UInt8) (memory : Bytes) (r : Reader) : Option Frame :=
  framed (r.unread memory) ((scanBase header memory r).map (Reader.unread · memory))

/-- Pass the decoded call sequence and switch directly to the cursor
interpreter. The C return value is computed from the read outcome. -/
def run (steps : List VectorOp) (sw : Switch) (header : UInt8) (memory : Bytes) (r : Reader) :
    Driver.Status × Option Frame :=
  let next := exec steps (readerOps memory) (sw.select (header.toNat / 16)) r
  (sw.result next.isSome,framed (r.unread memory) (next.map (Reader.unread · memory)))

theorem run_eq (h : UInt8) (mem : Bytes) (r : Reader) :
    run vectorOps program h mem r =
      (if (scanBaseFrame h mem r).isSome then .complete else .invalid,scanBaseFrame h mem r) := by
  simp only [run,result_eq,scanBaseFrame,framed,Option.isSome_map]
  rfl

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
