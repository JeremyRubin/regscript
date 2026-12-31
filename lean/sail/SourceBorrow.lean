import SourceConstant

/-! Conditions consume the bytes after rs_source has written its
  output. Prove that the span remains readable after both stores. -/
namespace RegScript.RV64.SailProof.SourceOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a : RAM}
  {text bytes : List Nat} {pc source fuel addr p len pool : Nat}
  {sel : UInt8} {bs : List UInt8}
variable {b : UInt8}

structure Borrow (domain : Nat → Prop) (m : RAM) (p : Nat) (bs : List UInt8) : Prop where
  room : p+bs.length < 2^64
  mapped : Mapped domain bs.length p
  bytes : ∀ i b, bs[i]? = some b → readLE m 1 (p + i) = b.toNat

theorem Borrow.keep (h : Borrow domain m p bs)
    (same : ∀ i, p ≤ i → i < p+bs.length → a i = m i) : Borrow domain a p bs := by
  refine ⟨h.room, h.mapped, ?_⟩
  intro i b read
  have := (List.getElem?_eq_some_iff.mp read).choose
  exact (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans (h.bytes i b read)

theorem Borrow.take (value : Borrow domain m p bs) (len : Nat) :
    Borrow domain m p (bs.take len) := by
  have := value.room
  refine ⟨by rw [List.length_take]; omega,
    fun i lo hi => value.mapped i lo (by rw [List.length_take] at hi; omega), ?_⟩
  intro i b found
  have := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_take] at this
  rw [List.getElem?_take, if_pos (by omega)] at found
  exact value.bytes i b found

theorem Borrow.drop (value : Borrow domain m p bs) {n : Nat} (bound : n ≤ bs.length) :
    Borrow domain m (p+n) (bs.drop n) := by
  have := value.room
  refine ⟨by rw [List.length_drop]; omega,
    fun i lo hi => value.mapped i (by omega) (by rw [List.length_drop] at hi; omega), ?_⟩
  intro i x found
  rw [List.getElem?_drop] at found
  rw [Nat.add_assoc]
  exact value.bytes _ x found

theorem Borrow.tail (value : Borrow domain m p (b::bs)) :
    Borrow domain m (p+1) bs := by
  have := value.room
  simp only [List.length_cons] at this
  refine ⟨by omega, ?_, ?_⟩
  · exact fun i lo hi => value.mapped i (by omega) (by rw [List.length_cons]; omega)
  intro i x found
  rw [Nat.add_assoc, Nat.add_comm 1 i]
  exact value.bytes (i+1) x found

theorem Borrow.stored (h : Borrow domain m p bs)
    (away : p+bs.length ≤ v 12 ∨ v 12+16 ≤ p) :
    Borrow domain (output v p bs.length m) p bs :=
  h.keep fun _ _ _ => output.keep (by omega)

theorem Borrow.one (fits : p+1 < 2^64) (mapped : Mapped domain 1 p)
    (byte : readLE m 1 p = b.toNat) : Borrow domain m p [b] := by
  refine ⟨fits, mapped, ?_⟩
  intro i x read
  cases i with
  | zero =>
    have eq : b = x := Option.some.inj read
    exact eq ▸ byte
  | succ i => simp at read

theorem Tables.small (data : Tables domain m) (i : Nat) (bound : i < 16) :
    Borrow domain m (0x1b714 + i) [i.toUInt8] := by
  obtain ⟨mapped, value⟩ := data.literal ⟨i, bound⟩
  apply Borrow.one (by omega) mapped
  exact value.trans (by simp [Nat.mod_eq_of_lt (show i < 256 by omega)])

theorem Tables.zeroSpan (data : Tables domain m) (n : Nat) (bound : n ≤ 256) :
    Borrow domain m 0x1b724 (List.replicate n 0) := by
  constructor
  · rw [List.length_replicate]; omega
  · intro k lo hi
    rw [List.length_replicate] at hi
    have mapped := (data.zeros ⟨k-0x1b724, by omega⟩).1
    dsimp only at mapped
    exact mapped k (by omega) (by omega)
  intro i b read
  obtain ⟨pos, value⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.getElem_replicate] at value
  rw [List.length_replicate] at pos
  subst b
  exact (data.zeros ⟨i, by omega⟩).2

/-- The policy handler updates both meter words before testing the
    borrowed bytes. An empty value has no bytes to protect. -/
def MeterClear (machine p len : Nat) :=
  len = 0 ∨ p+len ≤ machine+16 ∨ machine+24 ≤ p

def Reads (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc : Nat) (m : RAM) : Option (List UInt8) → Prop
  | none => Back text domain s v pc 0 m
  | some value =>
      ∃ p, Back text domain s v pc 1 (output v p value.length m) ∧
        Borrow domain (output v p value.length m) p value ∧ MeterClear (v 10) p value.length

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.SourceOp
