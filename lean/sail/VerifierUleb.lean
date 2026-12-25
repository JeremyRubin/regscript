import Link.Leaf
import RegScript.RVUlebMemory

/-! Use the complete separately checked ULEB reader, including failed
reads and cursor side effects, in any checked link. -/
namespace RegScript.RV64.SailProof

open RVUleb
open Compute (Byte)

noncomputable section

set_option maxRecDepth 4096

variable {s : Cpu} {r : Registers} {m : RAM} {domain : Nat → Prop}
  {pc data pos rd dst : Nat} {wire : List Byte}

private theorem digit_mapped (h : Mapped domain wire.length (data+pos)) (rd n a v : Nat)
    (mem : Event.read n a v ∈ visits rd data pos wire) : Mapped domain n a := by
  induction wire generalizing pos with
  | nil => contradiction
  | cons x xs ih =>
    simp only [visits, List.mem_cons, reduceCtorEq, false_or, Event.read.injEq] at mem
    simp only [List.length_cons] at h
    rcases mem with ⟨rfl, rfl, rfl⟩ | rest
    · exact fun p lo hi => h p lo (by omega)
    exact ih (fun p lo hi => h p (by omega) (by omega)) rest

theorem uleb_mapped (header : Mapped domain 24 rd)
    (digits : Mapped domain wire.length (data+pos)) (amount : Option Nat) (count n a v : Nat)
    (mem : Event.read n a v ∈ events rd dst data pos wire count amount) :
    Mapped domain n a := by
  simp only [events, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    Event.read.injEq] at mem
  rcases mem with (((len | idx) | ptr) | digit) | output
  · obtain ⟨rfl, rfl, rfl⟩ := len
    exact fun p lo hi => header p (by omega) (by omega)
  · obtain ⟨rfl, rfl, rfl⟩ := idx
    exact fun p lo hi => header p (by omega) (by omega)
  · split at ptr
    · contradiction
    simp only [List.mem_singleton, Event.read.injEq] at ptr
    obtain ⟨rfl, rfl, rfl⟩ := ptr
    exact fun p lo hi => header p lo (by omega)
  · refine digit_mapped ?_ _ _ _ _ digit
    rw [List.length_take]
    exact fun p lo hi => digits p lo (by omega)
  cases amount <;> simp [RVUleb.store] at output

structure UlebInput (domain : Nat → Prop) (m : RAM) (rd dst data pos : Nat) (wire : List Byte) : Prop where
  room : rd+24 ≤ 2^64
  output : dst+4 ≤ 2^64
  fits : pos+wire.length < 2^64
  endPtr : data+(pos+wire.length) ≤ 2^64
  apart : data+pos+wire.length ≤ rd+16 ∨ rd+24 ≤ data+pos
  separate : dst+4 ≤ rd+16 ∨ rd+24 ≤ dst
  header : Mapped domain 24 rd
  digits : Mapped domain wire.length (data+pos)
  base : readLE m 8 rd = data
  size : readLE m 8 (rd+8) = pos+wire.length
  cursor : readLE m 8 (rd+16) = pos
  bytes : ∀ i b, wire[i]? = some b → readLE m 1 (data+pos + i) = b.val

def consumedDigits (wire : List Byte) :=
  min 5 (min wire.length ((wire.takeWhile (fun b => !(b.val < 128))).length+1))

theorem verifier_uleb {image : List Nat} {base : Nat} (leaf : Link.Leaf image base ulebBytes)
    (entry : Ready s r (ptr base)) (ram : Covers s m domain)
    (link : r 1 = address pc)
    (input : UlebInput domain m (r 10) (r 11) data pos wire) :
    let parsed := RegScript.Header.readU32 wire
    let count := consumedDigits wire
    let after := applyStores (events (r 10) (r 11) data pos wire count (parsed.map Prod.fst)) m
    (∃ u, Preserved r u ∧ u 10 = (if parsed.isSome then 1 else 0) ∧
      Link.AtPC image domain s 54 pc u after) ∧
    readLE after 8 (r 10+16) = pos+count ∧
    (∀ n tail, parsed = some (n, tail) → readLE after 4 (r 11) = n ∧ tail = wire.drop count) ∧
    ∀ p, (p < r 10+16 ∨ r 10+24 ≤ p) → (parsed = none ∨ p < r 11 ∨ r 11+4 ≤ p) → after p = m p := by
  intro parsed count after
  have bounded : count ≤ wire.length := by unfold count consumedDigits; omega
  have small (v : Nat) (h : parsed.map Prod.fst = some v) : v < 2^32 := by
    obtain ⟨⟨n, tail⟩, ok, rfl⟩ := Option.map_eq_some_iff.mp h
    exact of_decide_eq_true (Option.filter_eq_some_iff.mp ok).2
  obtain ⟨ok, cursor, word, keep⟩ := RVUleb.memory input.fits bounded input.apart
    input.separate input.bytes input.base input.size input.cursor small
  obtain ⟨proof, suffix⟩ := RVUleb.call_wire r (r 10) (r 11) data pos wire
    input.room input.output input.fits input.endPtr
  rw [call, put_same (show r 10 = r 10 from rfl), put_same (show r 11 = r 11 from rfl)] at proof
  refine ⟨leaf.invoke entry ram link proof ok
    (uleb_mapped input.header input.digits _ _), cursor, ?_, ?_⟩
  · intro n tail valid
    change parsed = (parsed.map Prod.fst).map (fun v => (v, wire.drop count)) at suffix
    rw [valid] at suffix
    exact ⟨word n (by rw [valid]; rfl), congrArg Prod.snd (Option.some.inj suffix)⟩
  intro p idx dest
  exact keep p idx (dest.imp_left fun eq => by rw [eq]; rfl)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
