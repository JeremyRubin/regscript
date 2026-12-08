import RegScript.SLHSlice
import RegScript.SLHStream
import RegScript.Obligations

namespace RegScript.SLH
open VM Wire Proof

/-- The straight-line prefix through the second hash after SIGHASH. -/
def digestCode (k : Bytes) : List Instr := (prelude k).take 10

def digestTail (k : Bytes) : List Instr :=
  (prelude k).drop 10 ++ [.loop 14 16 forsBody, forsCompress, .loop 7 77 layerBody, compareRoot]

private theorem exec_append (ctx : Context) (frame : ExecFrame) (a b : List Instr) (s : Machine) :
    execCode ctx frame (a ++ b) s = (execCode ctx frame a s).bind (execCode ctx frame b) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest tail_ih =>
    simp only [List.cons_append, execCode, Option.bind_assoc]
    congr 1
    funext st
    apply tail_ih

set_option maxHeartbeats 1200000 in
private theorem digest_prefix (ctx : Context) (frame : ExecFrame) (k w : Bytes)
    (hk : k.length = 32) (hw : w.length = 7984) (funds : Nat) (out : Machine)
    (run : execCode {ctx with sha256 := Hash.sha256} frame (digestCode k)
      {stream := w, work := funds} = some out) :
    Hash.sha256 (w.take 64 ++ (w.drop 64).take 64) = k ∧
    ∃ msg, ctx.sighash 0xffffffff 0 = some msg ∧ msg.length = 32 ∧
      out.registers 7 = msg ∧
      out.registers 1 = Hash.sha256 ((w.drop 128).take 16 ++ (w.drop 64).take 64 ++ msg) ∧
      out.registers 8 = SLH128s.messageDigest (w.take 16) ((w.drop 64).take 64)
        ((w.drop 128).take 16) msg := by
  have vc : codeVC {ctx with sha256 := Hash.sha256} frame False (digestCode k)
      (fun st => out.registers 7 = st.registers 7 ∧ out.registers 1 = st.registers 1 ∧
        out.registers 8 = st.registers 8) {stream := w, work := funds} := by
    rw [codeVC_correct, run]
    exact ⟨rfl, rfl, rfl⟩
  have seed : bigEndian (field (unsigned (w.take 64)) 512 0 128) 16 = w.take 16 := by
    have hl : (w.take 64).length = 64 := by simp [hw]
    have hs := SLH128s.bits_slice (w.take 64) 0 16 (by omega)
    have hf : field (unsigned (w.take 64)) 512 0 128 = unsigned (w.take 16) := by
      simpa [SLH128s.bits, field, hw, List.take_take] using hs
    rw [hf]
    simpa [hw] using bigEndian_unsigned (w.take 16)
  cases msgEq : ctx.sighash 0xffffffff 0 with
  | none =>
    simp (config := {decide := true}) [digestCode, prelude, codeVC, instrVC, base, Machine.read,
      Machine.write, Machine.source, segments, observe_bind, observe_debit, observe_guarded,
      observe_guard, observe.eq_2, observe.eq_1, hashN, hk, hw, msgEq, units, blocks, Nat.sub_sub] at vc
  | some msg =>
    have fullHash (xs : Bytes) : (Hash.sha256 xs).take 32 = Hash.sha256 xs :=
      List.take_of_length_le (by simp)
    simp (config := {decide := true}) [digestCode, prelude, codeVC, instrVC, base, Machine.read,
      Machine.write, Machine.source, segments, observe_bind, observe_debit, observe_guarded,
      observe_guard, observe.eq_2, hashN, hk, hw, msgEq, units, blocks, Nat.sub_sub] at vc
    clear run
    repeat obtain ⟨_, vc⟩ := vc
    have opened : (Hash.sha256 (w.take 64 ++ (w.drop 64).take 64)).take 32 = k := by assumption
    refine ⟨by simpa only [fullHash] using opened, msg, rfl, by assumption, by assumption, ?_, ?_⟩
    · simp only [List.append_assoc]
      simpa only [fullHash] using (by assumption :
        out.registers 1 = (Hash.sha256 ((w.drop 128).take 16 ++ ((w.drop 64).take 64 ++ msg))).take 32)
    · simpa [seed, fullHash, SLH128s.messageDigest, List.append_assoc] using vc

/-- On every accepted execution, the state immediately after offset 64
contains the real default input digest in r7 and the two-stage H_msg in
r8. The randomizer, public seed and header are taken from the same stream. -/
theorem accepted_messageDigest (ctx : Context) (k w : Bytes) (hk : k.length = 32) (funds : Nat)
    (accepted : (evalLeaf {ctx with sha256 := Hash.sha256} (program k) w funds).isSome) :
    ∃ msg mid, ctx.sighash 0xffffffff 0 = some msg ∧ msg.length = 32 ∧
      execCode {ctx with sha256 := Hash.sha256} (.start (program k) (code k)) (digestCode k)
        {stream := w, work := funds} = some mid ∧ mid.registers 7 = msg ∧
      mid.registers 1 = Hash.sha256 ((w.drop 128).take 16 ++ (w.drop 64).take 64 ++ msg) ∧
      mid.registers 8 = SLH128s.messageDigest (w.take 16) ((w.drop 64).take 64)
        ((w.drop 128).take 16) msg := by
  have hw := accepted_stream_length _ _ _ hk _ accepted
  have splitCode : code k = digestCode k ++ digestTail k := rfl
  rw [evalLeaf, scan_program k hk] at accepted
  -- Keep the execution frame at the original whole program throughout.
  let ctx' := {ctx with sha256 := Hash.sha256}
  let frame := ExecFrame.start (program k) (code k)
  change ((execCode ctx' frame (code k) {stream := w, work := funds}).bind finish).isSome at accepted
  rw [splitCode, exec_append] at accepted
  cases he : execCode ctx' frame (digestCode k) {stream := w, work := funds} with
  | none => simp [he] at accepted
  | some mid =>
    obtain ⟨_, msg, lookup, size, r7, r1, r8⟩ := digest_prefix ctx frame k w hk hw funds mid he
    exact ⟨msg, mid, lookup, size, rfl, r7, r1, r8⟩

/-- The initial pair of 64-byte fields must open the literal commitment.
This is the check used to associate the public key and Pure context with
the hash input extracted by `accepted_messageDigest`. -/
theorem accepted_opening (ctx : Context) (k w : Bytes) (hk : k.length = 32) (funds : Nat)
    (accepted : (evalLeaf {ctx with sha256 := Hash.sha256} (program k) w funds).isSome) :
    Hash.sha256 (w.take 64 ++ (w.drop 64).take 64) = k := by
  obtain ⟨_, mid, _, _, run, _⟩ := accepted_messageDigest ctx k w hk funds accepted
  exact (digest_prefix ctx _ k w hk (accepted_stream_length _ _ _ hk _ accepted) funds mid run).1

end RegScript.SLH
