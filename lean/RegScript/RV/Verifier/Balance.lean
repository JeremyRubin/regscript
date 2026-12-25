import RegScript.RV.Verifier.Restore

/-! The pooled return path branches on the public result pointer and
the Boolean success value. The balance store itself is unconditional. -/
namespace RegScript.RV64.Verifier.Pooled

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def field (r : Registers) (m : RAM) (offset : Nat) := readLE m 4 (frame r + offset)

def balance (r : Registers) (m : RAM) (ok : Nat) :=
  if ok = 0 then 0 else field r m 8

def copy (r : Registers) (m : RAM) : List Event :=
  [.read 4 (frame r+20) (field r m 20), .write 4 (r 16+16) (field r m 20),
   .read 4 (frame r+4) (field r m 4), .read 4 (frame r+8) (field r m 8),
   .read 4 (frame r+12) (field r m 12), .read 4 (frame r+16) (field r m 16),
   .write 4 (r 16) (field r m 4), .write 4 (r 16+4) (field r m 8),
   .write 4 (r 16+8) (field r m 12), .write 4 (r 16+12) (field r m 16)]

def commit (r : Registers) (m : RAM) (ok : Nat) : List Event :=
  [.read 4 (frame r+8) (field r m 8), .write 4 (r 15) (balance r m ok)] ++
  ((if r 16 = 0 ∨ ok = 0 then [] else copy r m) ++ restoreReads r)

structure Resume (r s : Registers) : Prop where
  sp : s 2 = frame r
  receipt : s 8 = r 16
  balancePtr : s 9 = r 15
  regs : stable r s

variable {r s : Registers}

theorem resumed (keep : Preserved (args r) s) : Resume r s where
  sp := keep 2 rfl
  receipt := keep 8 rfl
  balancePtr := keep 9 rfl
  regs := by
    intro j vol ra sp fp s1
    have temp : j ≠ 16 := by intro e; subst j; contradiction
    rw [keep j vol]
    simp [args, pushed, put, ra, sp, fp, s1, temp]

private theorem Resume.update (h : Resume r s) (i v : Nat) (ok : volatile i = true) :
    Resume r (put s i v) := by
  have clean (j : Nat) (no : volatile j = false) : put s i v j = s j := by
    rw [put, if_neg]
    intro e
    rw [e, ok] at no
    contradiction
  exact ⟨(clean 2 rfl).trans h.sp, (clean 8 rfl).trans h.receipt,
    (clean 9 rfl).trans h.balancePtr, fun j vol a b c d =>
      (clean j vol).trans (h.regs j vol a b c d)⟩

private def load (a : Alu) (s : Registers) (i v : Nat) := put s i (a.signed 32 v)

private theorem publish (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+12) 27 s =
      .read 4 (a.plus (s 2) 20) fun blocks =>
      .write 4 (a.plus (s 8) 16) (a.low (a.signed 32 blocks)) <|
      .read 4 (a.plus (s 2) 4) fun spent =>
      .read 4 (a.plus (s 2) 8) fun remaining =>
      .read 4 (a.plus (s 2) 12) fun dispatches =>
      .read 4 (a.plus (s 2) 16) fun hashes =>
        let t := load a (load a (load a (load a (load a s 10 blocks) 10 spent)
          11 remaining) 12 dispatches) 13 hashes
        .write 4 (a.plus (s 8) 0) (a.low (t 10)) <|
        .write 4 (a.plus (s 8) 4) (a.low (t 11)) <|
        .write 4 (a.plus (s 8) 8) (a.low (t 12)) <|
        .write 4 (a.plus (s 8) 12) (a.low (t 13)) <|
        execute a code k 43 (put t 10 (a.plus 0 1)) := by rfl

private theorem debit (a : Alu) (s : Registers) (k : Nat) :
    execute a code (k+6) 21 s =
      .read 4 (a.plus (s 2) 8) fun left =>
        let t := put (load a s 11 left) 12 (a.subWord 0 (s 10))
        let u := put t 11 (a.mask (t 12) (t 11))
        .write 4 (a.plus (s 9) 0) (a.low (u 11)) <|
          if s 8 = 0 then execute a code (k+1) 43 u else
          if s 10 = 0 then execute a code k 43 u else execute a code k 27 u := by rfl

private theorem small (r : Registers) (m : RAM) (i : Nat) : field r m i < 2^32 :=
  read_fits m 4 _

private theorem low (r : Registers) (m : RAM) (i : Nat) :
    rv.low (rv.signed 32 (field r m i)) = field r m i := by
  change sx 32 (field r m i) % 2^32 = _
  have := small r m i
  unfold sx
  split <;> omega

private theorem masked (r : Registers) (m : RAM) {ok : Nat} (bit : ok = 0 ∨ ok = 1) :
    rv.low (rv.mask (rv.subWord 0 ok) (rv.signed 32 (field r m 8))) = balance r m ok := by
  rcases bit with rfl | rfl
  · change rv.low (0 &&& _) = 0
    rw [Nat.zero_and]
    rfl
  · change rv.low ((2^64-1) &&& sx 32 (field r m 8)) = field r m 8
    have fits : sx 32 (field r m 8) < 2^64 := by
      have := small r m 8
      unfold sx
      split <;> omega
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow fits]
    exact low r m 8

private theorem copy_trace (h : Caller r) (state : Resume r s) (m : RAM) (k : Nat) :
    (execute rv code (k+5+12) 27 s).reaches (copy r m ++ restoreReads r) (Returned r 1) := by
  have out (i : Nat) (hi : i ≤ 16) : rv.plus (s 8) i = r 16 + i := by
    rw [state.receipt]
    exact Nat.mod_eq_of_lt (by have := h.output; omega)
  have stack (i : Nat) (hi : i ≤ 20) : rv.plus (s 2) i = frame r + i := by
    rw [state.sp]
    exact Nat.mod_eq_of_lt (by have := h.stack; have := h.top; omega)
  rw [publish]
  refine ⟨rfl, stack 20 (by decide), small r m 20, rfl, out 16 (by decide), low r m 20,
    rfl, stack 4 (by decide), small r m 4, rfl, stack 8 (by decide), small r m 8,
    rfl, stack 12 (by decide), small r m 12, rfl, stack 16 (by decide), small r m 16,
    rfl, out 0 (by decide), low r m 4, rfl, out 4 (by decide), low r m 8,
    rfl, out 8 (by decide), low r m 12, rfl, out 12 (by decide), low r m 16, ?_⟩
  let final := put (load rv (load rv (load rv (load rv (load rv s 10 (field r m 20))
    10 (field r m 4)) 11 (field r m 8)) 12 (field r m 12)) 13 (field r m 16)) 10 (rv.plus 0 1)
  have last : Resume r final :=
    (((((state.update 10 _ rfl).update 10 _ rfl).update 11 _ rfl).update 12 _ rfl).update
      13 _ rfl).update 10 _ rfl
  exact restore h last.sp last.regs k

theorem commit_trace (h : Caller r) (state : Resume r s)
    (bit : s 10 = 0 ∨ s 10 = 1) (m : RAM) (k : Nat) :
    (execute rv code (k+23) 21 s).reaches (commit r m (s 10)) (Returned r (s 10)) := by
  have stack : rv.plus (s 2) 8 = frame r + 8 := by
    rw [state.sp]
    exact Nat.mod_eq_of_lt (by have := h.stack; have := h.top; omega)
  have addr : rv.plus (s 9) 0 = r 15 := by
    rw [state.balancePtr]
    exact Nat.mod_eq_of_lt h.balance
  rw [debit]
  refine ⟨rfl, stack, small r m 8, rfl, addr, masked r m bit, ?_⟩
  let t := put (load rv s 11 (field r m 8)) 12 (rv.subWord 0 (s 10))
  let u := put t 11 (rv.mask (t 12) (t 11))
  have next : Resume r u := ((state.update 11 _ rfl).update 12 _ rfl).update 11 _ rfl
  rw [state.receipt]
  by_cases empty : r 16 = 0
  · rw [if_pos empty, if_pos (Or.inl empty)]
    exact restore h next.sp next.regs (k+13)
  rw [if_neg empty]
  by_cases no : s 10 = 0
  · rw [if_pos no, if_pos (Or.inr no)]
    exact restore h next.sp next.regs (k+12)
  rw [if_neg no, if_neg (not_or.mpr ⟨empty, no⟩)]
  have one : s 10 = 1 := bit.resolve_left no
  have run := copy_trace h next m k
  rw [← one] at run
  exact run

end RegScript.RV64.Verifier.Pooled
