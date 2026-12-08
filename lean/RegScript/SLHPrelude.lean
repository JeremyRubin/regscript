import RegScript.SLHDigest

namespace RegScript.SLH
open VM Wire Proof SLH128s

/-- Register and stream state at entry to the fourteen FORS trees. -/
structure ForsEntry (st : Machine) (pad header sig digest : Bytes) : Prop where
  padReg : st.registers 2 = pad
  rootReg : st.registers 5 = (header.drop 16).take 16
  digestReg : st.registers 8 = digest
  treeReg : st.registers 9 = bigEndian (bits digest 170 54) 8
  leafReg : st.registers 10 = bigEndian (bits digest 231 9) 4
  addrReg : st.registers 11 = addressPrefix pad 0 (bits digest 170 54) 3 (bits digest 231 9)
  stream : st.stream = sig.drop 16
  stack : st.stack = []
  alt : st.alt = []

private theorem root_slice (header : Bytes) (size : header.length = 64) :
    bigEndian (field (unsigned header) 512 128 128) 16 = (header.drop 16).take 16 := by
  have eq := bits_slice header 16 16 (by omega)
  have len : ((header.drop 16).take 16).length = 16 := by simp [size]
  have v : field (unsigned header) 512 128 128 = unsigned ((header.drop 16).take 16) := by
    simpa [field, bits, size] using eq
  rw [v]
  simpa only [len] using bigEndian_unsigned ((header.drop 16).take 16)

set_option maxHeartbeats 1800000 in
private theorem digest_layout (ctx : Context) (frame : ExecFrame) (k w msg : Bytes)
    (hk : k.length = 32) (hw : w.length = 7984) (hm : ctx.sighash 0xffffffff 0 = some msg)
    (funds : Nat) (out : Machine) (run : execCode {ctx with sha256 := Hash.sha256} frame
      (digestCode k) {stream := w, work := funds} = some out) :
    out.registers 2 = w.take 64 ∧ out.registers 5 = (((w.drop 64).take 64).drop 16).take 16 ∧
    out.stream = w.drop 144 ∧ out.stack = [] ∧ out.alt = [] := by
  have vc : codeVC {ctx with sha256 := Hash.sha256} frame False (digestCode k)
      (fun st => out.registers 2 = st.registers 2 ∧ out.registers 5 = st.registers 5 ∧
        out.stream = st.stream ∧ out.stack = st.stack ∧ out.alt = st.alt)
      {stream := w, work := funds} := by
    rw [codeVC_correct, run]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  simp (config := {decide := true}) [digestCode, prelude, codeVC, instrVC, base, Machine.read,
    Machine.write, Machine.source, segments, observe_bind, observe_debit, observe_guarded,
    observe_guard, observe.eq_2, hashN, hk, hw, hm, units, blocks, Nat.sub_sub] at vc
  have slice := root_slice ((w.drop 64).take 64) (by simp [hw])
  repeat obtain ⟨_, vc⟩ := vc
  exact ⟨by assumption, (by assumption : out.registers 5 = _).trans slice,
    by assumption, by assumption, vc⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem selector_layout (ctx : Context) (frame : ExecFrame) (k pad header sig digest : Bytes)
    (s t : Machine) (h2 : s.registers 2 = pad) (h5 : s.registers 5 = (header.drop 16).take 16)
    (h8 : s.registers 8 = digest) (size : digest.length = 30)
    (sw : s.stream = sig.drop 16) (ss : s.stack = []) (sa : s.alt = [])
    (run : execCode ctx frame ((prelude k).drop 10) s = some t) : ForsEntry t pad header sig digest := by
  have vc : codeVC ctx frame False ((prelude k).drop 10)
      (fun st => t.registers 2 = st.registers 2 ∧ t.registers 5 = st.registers 5 ∧
        t.registers 8 = st.registers 8 ∧ t.registers 9 = st.registers 9 ∧
        t.registers 10 = st.registers 10 ∧ t.registers 11 = st.registers 11 ∧
        t.stream = st.stream ∧ t.stack = st.stack ∧ t.alt = st.alt) s := by
    rw [codeVC_correct, run]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp (config := {decide := true}) [prelude, codeVC, instrVC, base, Machine.write, Machine.source,
    segments, observe_bind, observe_debit, observe_guard, observe.eq_2,
    units, h2, h5, h8, size, ss, sa, sw, Nat.sub_sub] at vc
  iterate 10 obtain ⟨_, vc⟩ := vc
  obtain ⟨p, r, d, tree, leaf, addr, stream, stack, alt⟩ := vc
  have treeBits : field (unsigned digest) 240 170 54 = bits digest 170 54 := by
    simp [field, bits, size]
  have leafBits : field (unsigned digest) 240 231 9 = bits digest 231 9 := by
    simp [field, bits, size]
  rw [treeBits] at tree addr
  rw [leafBits] at leaf addr
  exact ⟨p, r, d, tree, leaf, by simpa [addressPrefix, List.append_assoc] using addr,
    stream, stack, alt⟩

/-- Identify the challenge and all of its initial selectors in an executed
prefix of the actual verifier. The stream advances past the randomizer to
the first FORS element and the registers retain the committed root. -/
theorem prelude_state (ctx : Context) (k w msg : Bytes) (hk : k.length = 32)
    (hw : w.length = 7984) (funds : Nat) (mid out : Machine)
    (hm : ctx.sighash 0xffffffff 0 = some msg)
    (digestRun : execCode {ctx with sha256 := Hash.sha256} (.start (program k) (code k))
      (digestCode k) {stream := w, work := funds} = some mid)
    (h8 : mid.registers 8 = messageDigest (w.take 16) ((w.drop 64).take 64)
      ((w.drop 128).take 16) msg)
    (run : execCode {ctx with sha256 := Hash.sha256} (.start (program k) (code k))
      (prelude k) {stream := w, work := funds} = some out) :
    ForsEntry out (w.take 64) ((w.drop 64).take 64) (w.drop 128) (mid.registers 8) := by
  obtain ⟨p, r, sw, ss, sa⟩ := digest_layout ctx _ k w msg hk hw hm funds mid digestRun
  have splitCode : prelude k = digestCode k ++ (prelude k).drop 10 := rfl
  rw [splitCode, execCode_append, digestRun, Option.bind_some] at run
  apply selector_layout _ _ k _ _ _ _ mid out p r rfl _ _ ss sa run
  · simp [h8, messageDigest]
  · simpa using sw

end RegScript.SLH
