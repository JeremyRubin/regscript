import RegScript.RVLinkedImages
import RegScript.RVSkip
import RegScript.RVVectorMemory

namespace RegScript.RVVector
open RV64 RVReader

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private def code := loadLinked skipVectorBytes 0

private theorem takeAt : embedded (load rsTakeBytes 0) code 24 = true := by decide +kernel
private theorem byteAt : embedded (load rsByteBytes 0) code 42 = true := by decide +kernel

private def start (m : Alu) (s : Registers) : Registers :=
  let t := put (put s 2 (m.plus (s 2) (2^64-32))) 8 (m.plus (s 10) 0)
  let u := put t 11 (m.left (s 11) 32)
  let v := put (put u 11 (m.right (u 11) 32)) 12 (m.plus 0 0)
  put (put v 1 (address 7)) 1 (address 9)

private theorem execute_start (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+9) 0 s =
      let sp := m.plus (s 2) (2^64-32)
      .write 8 (m.plus sp 24) (s 1) <|
      .write 8 (m.plus sp 16) (s 8) <|
      dispatch code.length (jalrTarget (address 7) 68) (start m s) (execute m code k) := by rfl

private theorem enter (s : Registers) :
    dispatch code.length (jalrTarget (address 7) 68) s (execute rv code 47) =
      execute rv code 47 24 s := by rfl

private def byteArgs (m : Alu) (s : Registers) : Registers :=
  let t := put (put s 11 (m.plus (s 2) 15)) 10 (m.plus (s 8) 0)
  put (put t 1 (address 12)) 1 (address 14)

private theorem execute_byte (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+5) 9 s =
      if s 10 = 0 then execute m code (k+4) 20 s else
        dispatch code.length (jalrTarget (address 12) 120) (byteArgs m s) (execute m code k) := by rfl

private def payloadArgs (m : Alu) (s : Registers) (n : Nat) : Registers :=
  let t := put (put (put s 11 n) 10 (m.plus (s 8) 0)) 12 (m.plus 0 0)
  put (put t 1 (address 18)) 1 (address 20)

private theorem execute_payload (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+6) 14 s =
      if s 10 = 0 then execute m code (k+5) 20 s else
        .read 1 (m.plus (s 2) 15) fun b =>
        dispatch code.length (jalrTarget (address 18) 24) (payloadArgs m s b)
          (execute m code k) := by rfl

private def exitRegs (m : Alu) (s : Registers) (ra fp : Nat) : Registers :=
  put (put (put s 1 ra) 8 fp) 2 (m.plus (s 2) 32)

private theorem execute_restore (m : Alu) (s : Registers) (k : Nat) :
    execute m code (k+4) 20 s =
      .read 8 (m.plus (s 2) 24) fun ra =>
      .read 8 (m.plus (s 2) 16) fun fp =>
        dispatch code.length (jalrTarget ra 0) (exitRegs m s ra fp) (execute m code k) := by rfl

private theorem zero_extend (n : Nat) (bound : n < 2^32) :
    rv.right (rv.left (sx 32 n) 32) 32 = n := by
  change slli (sx 32 n) 32 >>> 32 = n
  simp only [sx, slli, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  split <;> omega

private structure Frame (regs : Registers) (frame r : Nat) (s : Registers) : Prop where
  saved : Untouched regs s
  sp : s 2 = frame
  fp : s 8 = r

private theorem Frame.call {regs s t : Registers} {frame r : Nat}
    (before : Frame regs frame r s) (kept : Preserved s t) : Frame regs frame r t :=
  ⟨before.saved.call kept, (kept 2 rfl).trans before.sp, (kept 8 rfl).trans before.fp⟩

private structure Bounds (regs : Registers) (frame r : Nat) : Prop where
  ra : ReturnAddress 54 (regs 1)
  sp : regs 2 = frame+32
  stack : frame+32 < 2^64
  fp : regs 8 < 2^64
  reader : r+24 ≤ 2^64

private theorem finish {regs s : Registers} {frame r value k : Nat}
    (bounds : Bounds regs frame r) (state : Frame regs frame r s)
    (fuel : 4 ≤ k) (result : s 10 = value) :
    (execute rv code k 20 s).reaches (restore regs frame) (Returned regs value) := by
  obtain ⟨k, rfl⟩ : ∃ n, k = n+4 := ⟨k-4, by omega⟩
  have stk := bounds.stack
  rw [execute_restore, state.sp]
  refine ⟨rfl, Nat.mod_eq_of_lt (by change frame+24 < 2^64; omega), bounds.ra.fits,
    rfl, Nat.mod_eq_of_lt (by change frame+16 < 2^64; omega), bounds.fp, ?_⟩
  have saved : Untouched regs (exitRegs rv s (regs 1) (regs 8)) := by
    unfold exitRegs
    repeat first | exact state.saved | refine Untouched.update ?_ (by decide)
  refine return_to_caller bounds.ra (saved.restore rfl ?_ rfl) result _
  change add (s 2) 32 = _
  rw [state.sp, bounds.sp]
  exact Nat.mod_eq_of_lt stk

private def payload (wire : Bytes) :=
  match wire with
  | [] => 0
  | b :: bs => if b.toNat ≤ bs.length then 1 else 0

private theorem vector_ok (n : Nat) (wire : Bytes) :
    (if (Wire.vector n wire).isSome then 1 else 0) =
      if n ≤ wire.length then payload (wire.drop n) else 0 := by
  have head : wire[n]? = (wire.drop n).head? := by simp
  have avail := List.length_drop (i := n) (l := wire)
  unfold Wire.vector
  rw [head]
  cases rest : wire.drop n with
  | nil => simp [payload]
  | cons b bs =>
    rw [rest, List.length_cons] at avail
    change (if (Wire.fixed (n+1+b.toNat) wire).isSome then 1 else 0) = _
    rw [fixed_ok, if_pos (by omega : n ≤ wire.length), payload]
    split <;> split <;> omega

private theorem read_payload {regs s : Registers} {frame r data pos k : Nat} (wire : Bytes)
    (bounds : Bounds regs frame r) (state : Frame regs frame r s)
    (length : pos + wire.length < 2^64) (space : data + (pos + wire.length) < 2^64)
    (fuel : 20 ≤ k) (result : s 10 = if wire.head?.isSome then 1 else 0) :
    (execute rv code k 14 s).reaches (afterByte regs frame r data pos wire)
      (Returned regs (payload wire)) := by
  obtain ⟨k, rfl⟩ : ∃ n, k = n+20 := ⟨k-20, by omega⟩
  rw [execute_payload rv s (k+14), result]
  cases wire with
  | nil =>
    rw [if_pos (by rfl)]
    exact finish bounds state (by omega) result
  | cons b bs =>
    rw [if_neg (by simp)]
    have stk := bounds.stack
    have rd := bounds.reader
    rw [List.length_cons] at length space
    rw [state.sp]
    refine ⟨rfl, Nat.mod_eq_of_lt (by change frame+15 < 2^64; omega), b.toNat_lt, ?_⟩
    let args := payloadArgs rv s b.toNat
    have arg0 : args 10 = r := by
      change add (s 8) 0 = r
      rw [state.fp, add, Nat.mod_eq_of_lt (by omega), Nat.add_zero]
    have call := skip args r data (pos+1) b.toNat bs rd
      (by have := b.toNat_lt; omega) (by omega) (by omega) arg0 rfl rfl
    have ready : Frame regs frame r args := by
      refine ⟨?_, state.sp, state.fp⟩
      unfold args payloadArgs
      repeat first | exact state.saved | refine Untouched.update ?_ (by decide)
    change (execute rv code (k+14) 24 args).reaches _ _
    refine compose_call (pc := 20) (spare := k+4) (rest := restore regs frame) takeAt call
      rfl (by decide +kernel) (by decide) ?_
    intro t fuel limit kept value
    exact finish bounds (ready.call kept) (by omega) value

private theorem read_count {regs s : Registers} {frame r data pos n k : Nat} (wire : Bytes)
    (bounds : Bounds regs frame r) (state : Frame regs frame r s)
    (length : pos + wire.length < 2^64) (space : data + (pos + wire.length) < 2^64)
    (fuel : 37 ≤ k) (result : s 10 = if n ≤ wire.length then 1 else 0) :
    (execute rv code k 9 s).reaches (afterTake regs frame r data pos n wire)
      (Returned regs (if n ≤ wire.length then payload (wire.drop n) else 0)) := by
  obtain ⟨k, rfl⟩ : ∃ q, k = q+37 := ⟨k-37, by omega⟩
  rw [execute_byte rv s (k+32), result, afterTake]
  by_cases ok : n ≤ wire.length
  · simp only [if_pos ok, if_neg (by decide : ¬(1 : Nat) = 0)]
    have stk := bounds.stack
    have rd := bounds.reader
    have total : pos+n+(wire.drop n).length = pos+wire.length := by rw [List.length_drop]; omega
    let args := byteArgs rv s
    have a : args 10 = r := by
      change add (s 8) 0 = r
      rw [state.fp, add, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    have b : args 11 = frame+15 := by
      change add (s 2) 15 = _
      rw [state.sp, add, Nat.mod_eq_of_lt (by omega)]
    have call := call_byte args r (frame+15) data (pos+n) (wire.drop n) rd (by omega)
      (by omega) (by omega)
    rw [RV64.call, put_same a, put_same b] at call
    have ready : Frame regs frame r args := by
      refine ⟨?_, state.sp, state.fp⟩
      unfold args byteArgs
      repeat first | exact state.saved | refine Untouched.update ?_ (by decide)
    change (execute rv code (k+32) 42 args).reaches _ _
    refine compose_call (pc := 14) (spare := k+20) byteAt call rfl
      (by decide +kernel) (by decide) ?_
    intro t fuel limit kept value
    exact read_payload _ bounds (ready.call kept) (by omega) (by omega) (by omega) value
  · simp only [if_neg ok, if_true] at result ⊢
    exact finish bounds state (by omega) result

private theorem start_sp (m : Alu) (s : Registers) :
    start m s 2 = m.plus (s 2) (2^64-32) := by rfl

private theorem start_arg (m : Alu) (regs : Registers) (r n : Nat) :
    start m (put (put regs 10 r) 11 (sx 32 n)) 11 =
      m.right (m.left (sx 32 n) 32) 32 := by rfl

private theorem prepare (regs : Registers) (frame r data pos n : Nat) (wire : Bytes)
    (sp : regs 2 = frame+32) (stack : frame+32 < 2^64)
    (reader : r+24 ≤ 2^64) (count : n < 2^32)
    (length : pos+wire.length < 2^64) (space : data+(pos+wire.length) < 2^64) :
    let s := put (put regs 10 r) 11 (sx 32 n)
    let args := start rv s
    rv.plus (s 2) (2^64-32) = frame ∧ Frame regs frame r args ∧
      (run rv (load rsTakeBytes 0) 10 0 args).matches (takeEvents r 0 data pos n wire)
        (if n ≤ wire.length then 1 else 0) := by
  let s := put (put regs 10 r) 11 (sx 32 n)
  let args := start rv s
  have alloc : rv.plus (s 2) (2^64-32) = frame := by
    rw [show s 2 = frame+32 from sp]
    change add (frame+32) (2^64-32) = _
    rw [add]
    omega
  have ready : Frame regs frame r args := by
    refine ⟨?_, (start_sp rv s).trans alloc, ?_⟩
    · unfold args start s
      repeat first | exact .refl _ | refine Untouched.update ?_ (by decide)
    · change add r 0 = r
      exact Nat.mod_eq_of_lt (by omega)
  have take := skip args r data pos n wire reader (by omega) length (by omega)
    rfl ((start_arg rv regs r n).trans (zero_extend n count)) rfl
  exact ⟨alloc, ready, take⟩

/-- The linked routine calls rs_take, rs_byte, then rs_take again.
Each error path returns through the same two loads from the stack. -/
theorem call_vector (regs : Registers) (frame r data pos n : Nat) (wire : Bytes)
    (ra : ReturnAddress 54 (regs 1)) (sp : regs 2 = frame+32) (stack : frame+32 < 2^64)
    (fp : regs 8 < 2^64) (reader : r+24 ≤ 2^64) (count : n < 2^32)
    (length : pos+wire.length < 2^64) (space : data+(pos+wire.length) < 2^64) :
    (linked skipVectorBytes 56 (put (put regs 10 r) 11 (sx 32 n))).reaches
      (events regs frame r data pos n wire)
      (Returned regs (if (Wire.vector n wire).isSome then 1 else 0)) := by
  let s := put (put regs 10 r) 11 (sx 32 n)
  obtain ⟨alloc, ready, take⟩ := prepare regs frame r data pos n wire sp stack reader count length space
  have rest := compose_call (pc := 9) (spare := 37) (rest := afterTake regs frame r data pos n wire)
    (finish := Returned regs (if n ≤ wire.length then payload (wire.drop n) else 0))
    takeAt take rfl (by decide +kernel) (by decide)
    (fun _ _ fuel kept result => read_count wire ⟨ra, sp, stack, fp, reader⟩
      (ready.call kept) length space fuel result)
  change (execute rv code 56 0 s).reaches _ _
  rw [execute_start rv s 47, vector_ok]
  have f : rv.plus (s 2) (2^64-32) = frame := alloc
  simp only [f, enter, events]
  refine ⟨rfl, Nat.mod_eq_of_lt (by change frame+24 < 2^64; omega), rfl,
    rfl, Nat.mod_eq_of_lt (by change frame+16 < 2^64; omega), rfl, ?_⟩
  exact rest

/-- Supply only the initial reader and unread bytes. The count is
loaded from the local written by rs_byte, and the epilogue reloads
the saved registers from the bytes written by the prologue. -/
theorem drive_vector (regs : Registers) (frame r data pos n : Nat) (wire : Bytes) {mem : RAM}
    (ra : ReturnAddress 54 (regs 1)) (sp : regs 2 = frame+32) (stack : frame+32 < 2^64)
    (fp : regs 8 < 2^64) (reader : r+24 ≤ 2^64) (count : n < 2^32)
    (length : pos+wire.length < 2^64) (space : data+(pos+wire.length) < 2^64)
    (record : frame+32 ≤ r ∨ r+24 ≤ frame)
    (bytes : frame+32 ≤ data+pos ∨ data+pos+wire.length ≤ frame)
    (source : r+24 ≤ data+pos ∨ data+pos+wire.length ≤ r)
    (input : initial mem r data pos wire) :
    let run := (linked skipVectorBytes 56 (put (put regs 10 r) 11 (sx 32 n))).drive mem
    Returned regs (if (Wire.vector n wire).isSome then 1 else 0) run.1 ∧
      post regs frame r pos n wire mem run.2 := by
  have trace := call_vector regs frame r data pos n wire ra sp stack fp reader count length space
  obtain ⟨reads, writes⟩ := memory regs frame r data pos n wire ra.fits fp length
    record bytes source input
  obtain ⟨result, stores⟩ := reaches_drive trace reads
  exact ⟨result, stores.symm ▸ writes⟩

end RegScript.RVVector
