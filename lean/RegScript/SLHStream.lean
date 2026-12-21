import RegScript.SLHWire
import RegScript.SLHPath

namespace RegScript.SLH
open VM Wire

/-- Every ordinary instruction in the verifier has a fixed stream cost.
READ and PATH are the only base families that advance the cursor. -/
private def bytesRead (family : Nat) (args : Bytes) : Nat :=
  match family, args with
  | 0, [n] => n.toNat
  | 7, [_,_,mode,packed,node] =>
    (mode.toNat % 128 + (if node == 0xff then 1 else 0)) * (packed.toNat % 32 + 1)
  | _, _ => 0

private theorem base_read_count (ctx : Context) (pos : Nat) (it : Option Nat) (header : UInt8)
    (args : Bytes) (s t : Machine) (run : base ctx pos it header args s = some t) :
    s.stream.length = t.stream.length + bytesRead (header.toNat / 16) args := by
  unfold base at run
  split at run
  all_goals simp only [*, bytesRead, Nat.add_zero] at ⊢
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, ⟨_, middle⟩, read, write⟩ := run
    rw [Machine.write_stream write, Machine.read_stream_length read]
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, ⟨_, grouped⟩, groups, _, _, paid, debit, _, _, write⟩ := run
    rw [Machine.write_stream write, Machine.debit_stream debit, segments_stream groups]
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, run⟩ := run
    split at run <;> simp only [Option.bind_eq_some_iff] at run
    all_goals obtain ⟨_, _, _, _, _, debit, write⟩ := run
    all_goals rw [Machine.write_stream write, Machine.debit_stream debit]
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, _, _, _, _, _, _, write⟩ := run
    rw [Machine.write_stream write]
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨⟨_, _⟩, groups, _, _, _, debit, write⟩ := run
    rw [Machine.write_stream write, Machine.debit_stream debit, segments_stream groups]
  · exact path_stream_length run
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, _, _, _, debit, write⟩ := run
    rw [Machine.write_stream write, Machine.debit_stream debit]
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, _, _, _, debit, _, _, write⟩ := run
    rw [Machine.write_stream write, Machine.debit_stream debit]
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, run⟩ := run
    split at run
    · split at run
      · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at run
        obtain ⟨_, _, _, _, _, debit, _, _, rfl⟩ := run
        rw [Machine.debit_stream debit]
      · contradiction
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at run
      obtain ⟨_, _, _, _, _, debit, _, _, rfl⟩ := run
      rw [Machine.debit_stream debit]
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, _, _, _, debit, _, _, _, _, write⟩ := run
    rw [Machine.write_stream write, Machine.debit_stream debit]
  · exact chain_stream_length run
  · contradiction

mutual
  private def codeReads : List Instr → Option Nat
    | [] => some 0
    | i :: rest => return (← instrReads i) + (← codeReads rest)
  private def instrReads : Instr → Option Nat
    | .op _ header args =>
      if header.toNat / 16 = 11 then none else some (bytesRead (header.toNat / 16) args)
    | .loop n _ body => return (n.toNat + 1) * (← codeReads body)
    | .branch .. => none
end

private theorem repeat_reads (body : Nat → Machine → Option Machine) (cost : Nat)
    (each : ∀ i s t, body i s = some t → s.stream.length = t.stream.length + cost)
    (seq : List Nat) (s t : Machine) (run : seq.foldlM (fun st i => body i st) s = some t) :
    s.stream.length = t.stream.length + seq.length * cost := by
  induction seq generalizing s with
  | nil => cases run; simp
  | cons i tail ih =>
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at run
    obtain ⟨mid, first, rest⟩ := run
    rw [each _ _ _ first, ih _ rest, List.length_cons, Nat.succ_mul, Nat.add_assoc]

mutual
  private theorem codeReads_correct (ctx : Context) (frame : ExecFrame) (ops : List Instr)
      (s t : Machine) (cost : Nat) (shape : codeReads ops = some cost)
      (run : execCode ctx frame ops s = some t) : s.stream.length = t.stream.length + cost := by
    cases ops with
    | nil => cases shape; cases run; rfl
    | cons i rest =>
      simp only [codeReads, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at shape
      obtain ⟨a, ha, b, hb, rfl⟩ := shape
      simp only [execCode, Option.bind_eq_some_iff] at run
      obtain ⟨mid, first, later⟩ := run
      rw [instrReads_correct _ _ _ _ _ _ ha first, codeReads_correct _ _ _ _ _ _ hb later]
      omega
  private theorem instrReads_correct (ctx : Context) (frame : ExecFrame) (i : Instr)
      (s t : Machine) (cost : Nat) (shape : instrReads i = some cost)
      (run : execInstr ctx frame i s = some t) : s.stream.length = t.stream.length + cost := by
    cases i with
    | branch => contradiction
    | op pos header args =>
      simp only [instrReads] at shape
      split at shape
      · contradiction
      next h =>
        cases shape
        simp only [execInstr, h, ↓reduceIte, bind, Option.bind_eq_some_iff] at run
        obtain ⟨paid, debit, effect⟩ := run
        rw [← Machine.debit_stream debit]
        exact base_read_count _ _ _ _ _ _ _ effect
    | loop n len body =>
      simp only [instrReads, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at shape
      obtain ⟨k, hk, rfl⟩ := shape
      simp only [execInstr, bind, Option.bind_eq_some_iff, repeatBody] at run
      obtain ⟨paid, debit, _, _, start, ready, steps⟩ := run
      have each := fun i a b h => codeReads_correct ctx (frame.enter i) body a b k hk h
      have total := repeat_reads _ k each _ _ _ steps
      rw [Machine.debit_stream ready, Machine.debit_stream debit, List.length_range] at total
      exact total
end

set_option maxRecDepth 2400 in
/-- The length is forced by actual successful execution, for arbitrary
commitments, stream bytes, hash functions, signature digest and work. -/
theorem accepted_stream_length (ctx : Context) (k w : Bytes) (hk : k.length = 32) (funds : Nat)
    (accepted : (evalLeaf ctx (program k) w funds).isSome) : w.length = 7984 := by
  rw [evalLeaf, scan_program k hk] at accepted
  cases run : execCode ctx (.start (program k) (code k)) (code k) {stream := w, work := funds} with
  | none => simp [run] at accepted
  | some final =>
    have total := codeReads_correct _ _ _ _ _ 7984 (show codeReads (code k) = some 7984 by
      simp (config := {decide := true}) [code, prelude, forsBody, wotsBody, layerBody,
        forsCompress, compareRoot, codeReads, instrReads, bytesRead]) run
    simp only [run, Option.bind_some, finish] at accepted
    split at accepted
    next empty =>
      simp only [Bool.and_eq_true, List.isEmpty_iff] at empty
      simp [empty.1.1] at total
      exact total
    next => contradiction

end RegScript.SLH
