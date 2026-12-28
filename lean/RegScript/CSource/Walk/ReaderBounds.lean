import RegScript.CSource.Walk.ProgramReader

/-! Resident program pointers are offsets into one live byte allocation.
The machine, reader and saved frame are separate objects. Pointer addition
allows the one-past position, which cannot be used for a byte load. -/
namespace RegScript.CSource.Walk.ProgramReader

open RestrictedC.Verifier (Expr Program Stmt)
open Clang.Release (programReader)

private def add (memory : Bytes) (base offset : Nat) : Option Nat :=
  if offset < 2^64 ∧ base + offset ≤ memory.length then some (base + offset) else none

private def atOffset (memory : Bytes) (r : Reader) (offset : Nat) : Program → Option Nat
  | ⟨"rs_reader_at", "const uint8_t *", "static inline ",
      [⟨"r", "Reader *", none, none, false⟩, ⟨"offset", "size_t", none, none, false⟩],
      .block [.ret (.op "+" "const uint8_t *"
        (.load (.dot "data" "const uint8_t *" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *")))))
        (.load (.param "offset" "size_t")))]⟩ => do
    add memory (← r.data) offset
  | _ => none

def address (memory : Bytes) (r : Reader) (offset : Nat) :=
  atOffset memory r offset programReader[2].program

/-- Interpret the nonnegative program differences used by the LP64 walk.
The subtraction must fit ptrdiff_t before the uint32_t conversion. -/
private def absolute (memory : Bytes) (base : Nat) (r : Reader) (offset : Nat) : Program → Option UInt32
  | ⟨"rs_program_position", "uint32_t", "static inline ",
      [⟨"m", "Machine *", none, none, false⟩, ⟨"r", "Reader *", none, none, false⟩,
       ⟨"offset", "size_t", none, none, false⟩],
      .block [.ret (.cast .integral "uint32_t" (.op "-" "long"
        (.call "const uint8_t *" (.convert .function "const uint8_t *(*)(Reader *, size_t)"
          (.fn "rs_reader_at" "const uint8_t *(Reader *, size_t)"))
          [.load (.param "r" "Reader *"), .load (.param "offset" "size_t")])
        (.load (.arrow "program_start" "const uint8_t *" (.load (.param "m" "Machine *"))))))]⟩ => do
    let p ← address memory r offset
    guard (base ≤ p ∧ p - base < 2^63)
    return (p - base).toUInt32
  | _ => none

def position (memory : Bytes) (base : Nat) (r : Reader) (offset : Nat) :=
  absolute memory base r offset programReader[3].program

private def borrow (memory : Bytes) (base start len : Nat) : Program → Option Span
  | ⟨"rs_program_range", "RsSpan", "static inline ",
      [⟨"m", "Machine *", none, none, false⟩, ⟨"start", "size_t", none, none, false⟩,
       ⟨"length", "size_t", none, none, false⟩],
      .block [.ret (.load (.literal "RsSpan" (.init "RsSpan" [
        .op "+" "const uint8_t *"
          (.load (.arrow "program_start" "const uint8_t *" (.load (.param "m" "Machine *"))))
          (.load (.param "start" "size_t")), .load (.param "length" "size_t")])))]⟩ => do
    guard (len < 2^64)
    return ⟨some (← add memory base start), len⟩
  | _ => none

def range (memory : Bytes) (base start len : Nat) :=
  borrow memory base start len programReader[4].program

/-- The three fields of ReturnFrame used by the reader. -/
structure Saved where
  start : UInt32
  length : UInt32
  resume : UInt32

private def field (s : Saved) : Expr → Option Nat
  | .convert .unqual "uint32_t" (.arrow name "const uint32_t"
      (.load (.param "saved" "const ReturnFrame *"))) =>
    match name with
    | "start" => some s.start.toNat
    | "length" => some s.length.toNat
    | "resume" => some s.resume.toNat
    | _ => none
  | _ => none

private def store (memory : Bytes) (base : Nat) (s : Saved) (r : Reader) : Stmt → Option Reader
  | .eval (.op "=" "const uint8_t *"
      (.dot "data" "const uint8_t *" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *"))))
      (.op "+" "const uint8_t *"
        (.load (.arrow "program_start" "const uint8_t *" (.load (.param "m" "Machine *")))) x)) => do
    return {r with data := some (← add memory base (← field s x))}
  | .eval (.op "=" "size_t" (.dot "len" "size_t" (.arrow "bytes" "RsSpan" (.load (.param "r" "Reader *"))))
      (.convert .integral "size_t" x)) => do return {r with len := ← field s x}
  | .eval (.op "=" "size_t" (.arrow "pos" "size_t" (.load (.param "r" "Reader *")))
      (.convert .integral "size_t" x)) => do return {r with pos := ← field s x}
  | _ => none

private def restore (memory : Bytes) (base : Nat) (r : Reader) (s : Saved) : Program → Option Reader
  | ⟨"rs_resume", "void", "static inline ",
      [⟨"m", "Machine *", none, none, false⟩, ⟨"r", "Reader *", none, none, false⟩,
       ⟨"saved", "const ReturnFrame *", none, none, false⟩], .block body⟩ =>
    body.foldlM (store memory base s) r
  | _ => none

def resume (memory : Bytes) (base : Nat) (r : Reader) (s : Saved) :=
  restore memory base r s programReader[5].program

theorem address_eq {memory : Bytes} {base offset : Nat} {r : Reader}
    (live : r.Live memory (2^64-1)) (ptr : r.data = some base) (inside : offset ≤ r.len) :
    address memory r offset = some (base + offset) ∧ base + offset ≤ memory.length := by
  have bound := live.backing
  simp only [ptr, Option.getD_some] at bound
  have := live.fits
  have ok : offset < 2^64 ∧ base + offset ≤ memory.length := by omega
  change (r.data.bind fun b => add memory b offset) = _ ∧ _
  simp [ptr, add, ok]

theorem position_eq {memory : Bytes} {base start offset : Nat} {r : Reader}
    (live : r.Live memory (2^64-1)) (ptr : r.data = some (base + start))
    (small : start + r.len < 2^32) (inside : offset ≤ r.len) :
    position memory base r offset = some (start + offset).toUInt32 ∧
      (start + offset).toUInt32.toNat = start + offset := by
  refine ⟨?_,UInt32.toNat_ofNat_of_lt' (by change start + offset < 2^32; omega)⟩
  change (do
    let p ← address memory r offset
    guard (base ≤ p ∧ p - base < 2^63)
    return (p - base).toUInt32) = _
  simp [guard, (address_eq live ptr inside).1, Nat.add_assoc, show start + offset < 2^63 by omega]

theorem range_live {memory : Bytes} {base start len : Nat}
    (backed : base + start + len ≤ memory.length) (small : start + len < 2^32) :
    range memory base start len = some ⟨some (base + start),len⟩ ∧
      (Reader.mk ⟨some (base + start),len⟩ 0).Live memory (2^64-1) := by
  refine ⟨?_,⟨Nat.zero_le _, by change len ≤ _; omega, backed, by simp⟩⟩
  change (do
    guard (len < 2^64)
    return (⟨some (← add memory base start),len⟩ : Span)) = _
  simp [guard, add, show len < 2^64 by omega, show start < 2^64 by omega, show base + start ≤ memory.length by omega]

theorem resume_live {memory : Bytes} {base : Nat} {s : Saved} (r : Reader)
    (backed : base + s.start.toNat + s.length.toNat ≤ memory.length)
    (inside : s.resume.toNat ≤ s.length.toNat) :
    let caller := Reader.mk ⟨some (base + s.start.toNat),s.length.toNat⟩ s.resume.toNat
    resume memory base r s = some caller ∧ caller.Live memory (2^64-1) := by
  have := s.length.toNat_lt
  refine ⟨?_,⟨inside, by change s.length.toNat ≤ _; omega, backed, by simp⟩⟩
  change ((add memory base s.start.toNat).bind fun p => some {r with data := some p}).bind
    (fun t => some (Reader.mk ⟨t.data,s.length.toNat⟩ s.resume.toNat)) = _
  have := s.start.toNat_lt
  simp [add, show s.start.toNat < 2^64 by omega, show base + s.start.toNat ≤ memory.length by omega]

/-- Saving the caller at offset zero and narrowing its two size_t fields
preserves the exact reader across a call, even at the end of its range. -/
theorem resume_position {memory : Bytes} {base start : Nat} {caller : Reader} (callee : Reader)
    (live : caller.Live memory (2^64-1)) (ptr : caller.data = some (base + start))
    (small : start + caller.len < 2^32) :
    (do
      let saved ← position memory base caller 0
      resume memory base callee ⟨saved, caller.len.toUInt32, caller.pos.toUInt32⟩) = some caller := by
  obtain ⟨pos,exactStart⟩ := position_eq live ptr small (Nat.zero_le _)
  simp only [Nat.add_zero] at pos exactStart
  rw [pos]
  have inside := live.cursor
  have backed := live.backing
  simp only [ptr, Option.getD_some] at backed
  have exactLen := UInt32.toNat_ofNat_of_lt' (show caller.len < 2^32 by omega)
  have exactPos := UInt32.toNat_ofNat_of_lt' (show caller.pos < 2^32 by omega)
  let s : Saved := ⟨start.toUInt32,caller.len.toUInt32,caller.pos.toUInt32⟩
  have ok := resume_live (memory := memory) (base := base) (s := s) callee
    (by simpa only [s, exactStart, exactLen] using backed)
    (by simpa only [s, exactLen, exactPos] using inside)
  refine ok.1.trans ?_
  simp only [s, exactStart, exactLen, exactPos, ← ptr]

end RegScript.CSource.Walk.ProgramReader
