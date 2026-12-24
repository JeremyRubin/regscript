import VerifierOperandWord
import VerifierCompact
import VerifierOperandReader
import RegScript.CSource.Memory.UlebCursor
import RegScript.CSourcePolicyRead

/-! Compare the Clang imports of the reader functions with Sail. -/
namespace RegScript.RV64.SailProof

open CSource Verifier

noncomputable section

namespace Readers

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {v : Registers} {m : RAM}
  {base pc data : Nat} {memory : Bytes} {r : Reader}

/-- The Clang loop and the relocated CPU update the same cursor, even
on a bad digit. The C store flag controls which bytes may change. -/
theorem uleb (leaf : Link.Leaf text base ulebBytes) (entry : Ready s v (ptr base))
    (ram : Covers s m domain) (link : v 1 = address pc) (live : r.Live memory (2^64-1))
    (input : UlebInput domain m (v 10) (v 11) data r.pos ((r.unread memory).map UInt8.toFin)) :
    ∃ (next : Reader) (out : Option Nat) (w : Registers) (a : RAM),
      (UlebCursor.execute memory r).map UlebCursor.effect = some (next, out.isSome, out) ∧
      next.Live memory (2^64-1) ∧ Preserved v w ∧ w 10 = (if out.isSome then 1 else 0) ∧
      Link.AtPC text domain s 54 pc w a ∧ readLE a 8 (v 10+16) = next.pos ∧
      (∀ x, out = some x → readLE a 4 (v 11) = x) ∧
      ∀ i, (i < v 10+16 ∨ v 10+24 ≤ i) → (out = none ∨ i < v 11 ∨ v 11+4 ≤ i) →
        a i = m i := by
  obtain ⟨value, exec, valid, parsed⟩ := UlebCursor.execute_live live
  obtain ⟨⟨w, keep, status, run⟩, cursor, word, same⟩ :=
    verifier_uleb leaf entry ram link input
  refine ⟨_, value, w, _, exec, valid, keep, ?_, run, cursor, ?_, ?_⟩
  · rw [← parsed, Option.isSome_map] at status
    exact status
  · intro x stored
    rw [stored] at parsed
    exact (word x _ parsed.symm).1
  intro i idx dest
  exact same i idx (dest.imp_left fun eq => by rw [← parsed, eq]; rfl)

def pointer (start : Nat) (data : Option Nat) :=
  (data.map (start + ·)).getD 0

/-- A borrowed span points into the original allocation. Only the
reader must be backed for loads. A null output still permits a skip. -/
theorem take (leaf : Link.Leaf text base rsTakeBytes) (entry : Ready s v (ptr base))
    (ram : Covers s m domain) (link : v 1 = address pc) (live : r.Live memory (2^64-1))
    {start : Nat} (nonzero : 0 < start) (limit : start + memory.length < 2^64)
    (header : OperandReader (v 10) (pointer start r.data) r.len m (r.unread memory))
    (mapped : Mapped domain 24 (v 10)) (old : Option Span) (null : v 12 = 0 ↔ old = none)
    (room : v 12 + 16 ≤ 2^64)
    (apart : v 12 = 0 ∨ v 12 + 16 ≤ v 10 ∨ v 10 + 24 ≤ v 12) :
    let (ok, next, result) := Reader.take (v 11) r old
    ∃ w a, Preserved v w ∧ w 10 = (if ok then 1 else 0) ∧
      Link.AtPC text domain s 18 pc w a ∧ readLE a 8 (v 10+16) = next.pos ∧
      (ok = false → a = m) ∧
      (∀ span, ok = true → result = some span →
        readLE a 8 (v 12) = pointer start span.data ∧ readLE a 8 (v 12+8) = span.len) ∧
      ∀ i, (i < v 10+16 ∨ v 10+24 ≤ i) → (v 12 = 0 ∨ i < v 12 ∨ v 12+16 ≤ i) → a i = m i := by
  have := live.cursor
  have total : r.pos + (r.len - r.pos) = r.len := by omega
  have length : r.pos + (r.len - r.pos) < 2^64 := by rw [total]; exact header.fits
  have pos : readLE m 8 (v 10+16) = r.pos := by
    rw [header.pos, Reader.unread_length live]
    omega
  obtain ⟨w, keep, status, run⟩ := verifier_take leaf entry ram link header.room room
    length apart mapped header.data (header.size.trans total.symm) pos
  rw [Reader.take_eq]
  by_cases ok : v 11 ≤ r.len - r.pos
  · rw [if_pos ok] at status ⊢
    refine ⟨w, _, keep, status, run, Take.cursor _ _ _ _ length ok, by simp, ?_,
      Take.outside _ _ _ _ _ _ _⟩
    intro span _ written
    obtain ⟨s, someOut, rfl⟩ := Option.map_eq_some_iff.mp written
    have valid : v 12 ≠ 0 := by simp [null, someOut]
    obtain ⟨ptr, size⟩ := Take.span m (pointer start r.data) length ok valid
      (apart.resolve_left valid)
    refine ⟨ptr.trans ?_, size⟩
    have backing := live.backing
    cases eq : r.data with
    | none => rfl
    | some i =>
      rw [eq] at backing
      change i + r.len ≤ memory.length at backing
      change (if start + i = 0 then 0 else (start + i + r.pos) % 2^64) = start + (i + r.pos)
      rw [if_neg (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  rw [if_neg ok] at status ⊢
  rw [Take.after, if_neg ok] at run
  exact ⟨w, m, keep, status, run, pos, fun _ => rfl, by simp, fun _ _ _ => rfl⟩

def byteResult (memory : Bytes) (r : Reader) (old : UInt8) : Bool × Reader × UInt8 :=
  match r.unread memory with
  | [] => (false, r, old)
  | b :: _ => (true, r.skip 1, b)

/-- Even an empty reader needs a mapped header. Only an actual byte
read needs backing for the data. At EOF the old output is unchanged. -/
theorem byte (leaf : Link.Leaf text base rsByteBytes) (entry : Ready s v (ptr base))
    (ram : Covers s m domain) (link : v 1 = address pc) (live : r.Live memory (2^64-1))
    (h : OperandReader (v 10) data r.len m (r.unread memory))
    (mapped : Mapped domain 24 (v 10))
    (program : r.unread memory ≠ [] → Mapped domain r.len data)
    (fits : v 11 < 2^64) (away : v 11 < v 10 ∨ v 10+24 ≤ v 11)
    (old : UInt8) (initial : readLE m 1 (v 11) = old.toNat) :
    ∃ (ok : Bool) (next : Reader) (b : UInt8) (w : Registers) (a : RAM),
      Reader.load memory r old = some (ok, next, b) ∧
      byteResult memory r old = (ok, next, b) ∧ Preserved v w ∧
      w 10 = (if ok then 1 else 0) ∧ Link.AtPC text domain s 12 pc w a ∧
      readLE a 8 (v 10+16) = next.pos ∧ readLE a 1 (v 11) = b.toNat ∧
      (ok = false → a = m) ∧
      ∀ i, (i < v 10+16 ∨ v 10+24 ≤ i) → i ≠ v 11 → a i = m i := by
  have len := Reader.unread_length live
  have := live.cursor
  obtain ⟨w, keep, status, run⟩ := verifier_byte leaf entry ram link mapped program h fits
  cases xs : r.unread memory with
  | nil =>
    rw [xs] at status run len
    have eof : r.pos = r.len := by simp at len; omega
    refine ⟨false, r, old, w, m, Reader.byte_eof _ _ _ eof, by rw [byteResult, xs], keep, status, run, ?_,
      initial, fun _ => rfl, fun _ _ _ => rfl⟩
    rw [h.pos, xs, List.length_nil, Nat.sub_zero, eof]
  | cons b rest =>
    have read := PolicyRead.byte_step live
    rw [xs, List.head?_cons, Option.map_some] at read
    have loaded : Reader.load memory r 0 = some (true, r.skip 1, b) := by
      simp [Reader.byte?, Option.bind_eq_some_iff] at read
      grind
    have pos : r.len - (b :: rest).length = r.pos := by rw [← xs, len]; omega
    rw [xs] at status run len
    have room := live.fits
    have nonempty : r.pos ≠ r.len := by simp at len; omega
    have copy : Reader.load memory r old = some (true, r.skip 1, b) := by
      simp only [Reader.load_eq, RestrictedC.rsByte, RestrictedC.runByte, nonempty,
        ↓reduceIte] at loaded ⊢
      exact loaded
    refine ⟨true, r.skip 1, b, w, _, copy, by rw [byteResult, xs], keep, status, run, ?_,
      read_store _ 1 _ _ b.toNat_lt, by simp, ?_⟩
    · simp only [operandByteRAM, OperandReader.advance, pos]
      rw [read_disjoint _ _ _ _ _ _ (by omega)]
      exact read_store _ 8 _ _ (by change _ < 2^64; omega)
    intro i cursor dst
    simp only [operandByteRAM, OperandReader.advance]
    rw [store_outside _ _ _ _ _ (by omega), store_outside _ _ _ _ _ cursor]

end Readers

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof
