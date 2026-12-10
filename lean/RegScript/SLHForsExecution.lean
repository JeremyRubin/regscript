import RegScript.SLHPrelude
import RegScript.SLHLayerState
import RegScript.Obligations
import RegScript.SLHFields
import RegScript.SLHInstructions
import RegScript.SLHPathBinding
import RegScript.SLHWire

namespace RegScript.SLH
open VM SLH128s Proof

private theorem path_funded (ctx : Context) (i : Option Nat) (s : Machine)
    (P : Machine → Prop) (obs : Proof.observe False P (path ctx i 15 11 12 0x8c 0x6f 0xff s))
    (hp : (s.registers 11).length = 78) : 42 ≤ s.work := by
  cases run : path ctx i 15 11 12 0x8c 0x6f 0xff s with
  | none => simp [run, Proof.observe] at obs
  | some t =>
    simp only [path, bind, Option.bind_eq_some_iff] at run
    obtain ⟨pre, source, _, _, _, _, paid, debit, _⟩ := run
    have eq : pre = s.registers 11 := (Option.some.inj source).symm
    simp [Machine.debit, eq, hp, blocks, units] at debit
    exact debit.1

/-- One successful FORS iteration consumes its secret and twelve siblings,
pushes the corresponding FIPS 205 tree root, and costs 46 work units. -/
theorem fors_body (ctx : Context) (frame : ExecFrame) (st : Machine) (i : Nat)
    (secret : Bytes) (siblings : List Bytes) (tail : Bytes) (hi : i < 14)
    (hd : (st.registers 8).length = 30) (hp : (st.registers 11).length = 78)
    (hs : secret.length = 16) (hdepth : siblings.length = 12)
    (hwidth : ∀ s ∈ siblings, s.length = 16)
    (hstream : st.stream = secret ++ (siblings.flatten ++ tail))
    (hstack : st.stack.length + st.alt.length < 1000) (t : Machine)
    (run : execCode {ctx with sha256 := Hash.sha256} (frame.enter i) forsBody st = some t) :
    let index := forsIndex (st.registers 8) i
    let tree := forsTree (st.registers 11) index secret siblings
    t = {st with
        registers := fun r => if r.val = 12 then bigEndian index 4 else st.registers r
        stack := tree :: st.stack
        stream := tail
        work := st.work - 46} := by
  let digit := bits (st.registers 8) (12*i) 12
  let index := forsIndex (st.registers 8) i
  have hD : digit < 4096 := Nat.mod_lt _ (by decide)
  have hI : index < 256^4 := by dsimp [index, forsIndex, digit] at *; omega
  have range : i*12+12 ≤ 240 := by omega
  have ord : unsigned [UInt8.ofNat i] = i := by
    simp [unsigned, UInt8.toNat_ofNat_of_lt' (show i < 256 by omega)]
  have cut : field (unsigned (st.registers 8)) 240 (i*12) 12 = digit := by
    simp only [digit, bits, field, hd, Nat.mul_comm 12 i]
  have small : unsigned (bigEndian digit 2) = digit := unsigned_bigEndian _ _ (by omega)
  have restored : (i <<< 12) + digit = index := by simp [Nat.shiftLeft_eq, index, forsIndex, digit]
  have vc : codeVC {ctx with sha256 := Hash.sha256} (frame.enter i) False forsBody (fun u => t = u) st := by
    rw [codeVC_correct, run]; rfl
  simp (config := {decide :=true}) [forsBody, codeVC, instrVC, base, Machine.source, Machine.write,
    observe_bind, observe_debit, observe_guard, observe.eq_2, units, hd, range, cut, ord,
    small, hD, Nat.sub_sub] at vc
  repeat obtain ⟨_, vc⟩ := vc
  have writes (r : Register) : (if r.val = 12 then bigEndian index 4 else
      if r.val = 12 then bigEndian digit 2 else st.registers r) =
      (if r.val = 12 then bigEndian index 4 else st.registers r) := by
    by_cases hit : r.val = 12 <;> simp [hit]
  simp only [restored, writes] at vc
  let paid := {st with registers := fun r => if r.val = 12 then bigEndian index 4 else st.registers r,
                       work := st.work - 4}
  change observe False (fun u => t = u) (path {ctx with sha256 := Hash.sha256} (some i)
    15 11 12 0x8c 0x6f 0xff paid) at vc
  have pe : (paid.registers 11).length = 78 := hp
  have funded := path_funded _ _ _ _ vc pe
  have val : unsigned (paid.registers 12) = index := unsigned_bigEndian _ _ hI
  have res := path_fors ctx (some i) paid secret siblings tail pe (bigEndian_length ..)
    (val ▸ hI) hs hdepth hwidth hstream funded hstack
  dsimp only at res
  rw [res] at vc
  change t = _ at vc
  rw [val] at vc
  simpa (config := {decide := true}) [paid, forsTree, Nat.sub_sub] using vc

private def roots (pre digest sig : Bytes) (n : Nat) : List Bytes :=
  (List.range n).map (signatureForsTree pre digest sig)

private structure Progress (st mid : Machine) (sig : Bytes) (n : Nat) : Prop where
  regs : ∀ r : Register, r.val ≠ 12 → mid.registers r = st.registers r
  stack : mid.stack = (roots (st.registers 11) (st.registers 8) sig n).reverse
  alt : mid.alt = []
  stream : mid.stream = sig.drop (16 * (1+n*13))

private theorem repeat_fors (ctx : Context) (frame : ExecFrame) (st : Machine) (sig : Bytes)
    (hs : sig.length = 7856) (hd : (st.registers 8).length = 30)
    (hp : (st.registers 11).length = 78) (ss : st.stack = []) (sa : st.alt = [])
    (sw : st.stream = sig.drop 16) (n : Nat) (hn : n ≤ 14) (out : Machine)
    (run : repeatBody (fun i => execCode {ctx with sha256 := Hash.sha256} (frame.enter i) forsBody)
      n st = some out) : Progress st out sig n := by
  induction n generalizing out with
  | zero =>
    change some st = some out at run
    cases run
    exact ⟨fun _ _ => rfl, ss, sa, sw⟩
  | succ i ih =>
    simp only [repeatBody, List.range_succ, List.foldlM_append, bind, Option.bind_eq_some_iff,
      List.foldlM_cons, List.foldlM_nil, pure, Option.some.injEq] at run
    obtain ⟨mid, before, next, step, rfl⟩ := run
    have prev := ih (by omega) mid before
    let first := 1+i*13
    let sib := authPath sig (first+1) 12
    let tail := sig.drop (16*(1+(i+1)*13))
    have cursor : mid.stream = element sig first ++ (sib.flatten ++ tail) := by
      rw [prev.stream]
      have a : 1+(i+1)*13 = (first+1)+12 := by dsimp [first]; omega
      have b : 16*(first+1) = 16*first+16 := by omega
      simp only [sib, tail, a, ← authPath_stream, b, element, ← List.drop_drop]
      exact (List.take_append_drop ..).symm
    have d8 := prev.regs 8 (by decide)
    have a11 := prev.regs 11 (by decide)
    have hstack : mid.stack.length + mid.alt.length < 1000 := by
      simp [prev.stack, prev.alt, roots]; omega
    have eq := fors_body ctx frame mid i (element sig first) sib tail (by omega)
      (d8 ▸ hd) (a11 ▸ hp) (element_width sig first (by dsimp [first]; omega))
      (by simp [sib, authPath]) (authPath_widths _ _ _ (by dsimp [first]; omega)) cursor hstack next step
    cases eq
    constructor
    · intro r hr; simp [hr, prev.regs r hr]
    · simp [roots, List.range_succ, prev.stack, d8, a11, signatureForsTree, first, sib]
    · exact prev.alt
    · rfl

private theorem compress_fors (ctx : Context) (frame : ExecFrame) (s t : Machine)
    (rs : List Bytes) (pad : Bytes) (tree leaf : Nat) (stack : s.stack = rs.reverse)
    (count : rs.length = 14) (h2 : s.registers 2 = pad)
    (h9 : s.registers 9 = bigEndian tree 8) (h10 : s.registers 10 = bigEndian leaf 4)
    (run : execInstr {ctx with sha256 := Hash.sha256} frame forsCompress s = some t) :
    t.registers 13 = hash16 (addressPrefix pad 0 tree 4 leaf ++ List.replicate 8 0 ++ rs.flatten) ∧
    (∀ r : Register, r.val ≠ 13 → t.registers r = s.registers r) ∧
    t.stream = s.stream ∧ t.stack = [] ∧ t.alt = s.alt := by
  have get : ∀ r : Register, t.registers r = (fun z => z.registers r) t := fun _ => rfl
  have vc : instrVC {ctx with sha256 := Hash.sha256} frame False forsCompress
      (fun m => (∀ r, t.registers r = m.registers r) ∧ t.stream = m.stream ∧
        t.stack = m.stack ∧ t.alt = m.alt) s := by
    rw [instrVC_correct, run]
    exact ⟨get,rfl,rfl,rfl⟩
  have takeRoots : rs.reverse.take 14 = rs.reverse := List.take_of_length_le (by simp [count])
  have dropRoots : rs.reverse.drop 14 = [] := List.drop_of_length_le (by simp [count])
  simp (config := {decide := true}) [forsCompress, instrVC, base, segments,
    Machine.write, Machine.source, observe_bind, observe_debit, observe_guard,
    observe.eq_2, stack, count, takeRoots, dropRoots, h2, h9, h10,
    units, blocks, hashN_sha256_16] at vc
  repeat obtain ⟨_, vc⟩ := vc
  rename_i regs stream empty
  refine ⟨?_, ?_, stream, empty, vc⟩
  · simpa (config := {decide := true}) [addressPrefix, List.append_assoc] using regs (13 : Register)
  · intro r hr
    simpa [hr] using regs r

/-- Every successful execution of the published FORS loop and compression
produces the independent FIPS 205 root and positions the stream at XMSS. -/
theorem fors_execution (ctx : Context) (frame : ExecFrame) (s t : Machine)
    (pad header sig digest : Bytes) (size : pad.length = 64) (hs : sig.length = 7856)
    (hd : digest.length = 30) (entry : ForsEntry s pad header sig digest)
    (run : execCode {ctx with sha256 := Hash.sha256} frame [.loop 13 16 forsBody, forsCompress] s = some t) :
    let tree := bits digest 170 54
    let leaf := bits digest 231 9
    LayerState pad ((header.drop 16).take 16) sig 183 tree leaf (forsRoot pad digest sig tree leaf) t := by
  dsimp only
  simp only [execCode, Option.bind_eq_some_iff, Option.some.injEq] at run
  obtain ⟨mid, loop, last, comp, same⟩ := run
  subst last
  simp only [execInstr, bind, Option.bind_eq_some_iff] at loop
  obtain ⟨paid, d1, _, _, st, d2, iterations⟩ := loop
  have hp : (s.registers 11).length = 78 := by rw [entry.addrReg]; simp [addressPrefix, size]
  unfold Machine.debit at d1 d2
  split at d1 <;> cases d1
  split at d2 <;> cases d2
  have pg := repeat_fors ctx frame {s with work := s.work - 1 - units 16} sig hs (entry.digestReg ▸ hd)
    hp
    entry.stack entry.alt entry.stream 14 (by decide) mid iterations
  have r2 := (pg.regs 2 (by decide)).trans entry.padReg
  have r5 := (pg.regs 5 (by decide)).trans entry.rootReg
  have r9 := (pg.regs 9 (by decide)).trans entry.treeReg
  have r10 := (pg.regs 10 (by decide)).trans entry.leafReg
  obtain ⟨root, regs, stream, stack, alt⟩ := compress_fors ctx frame mid t _ pad _ _ pg.stack
    (by simp [roots]) r2 r9 r10 comp
  refine ⟨(regs 2 (by decide)).trans r2, (regs 5 (by decide)).trans r5,
    (regs 9 (by decide)).trans r9, (regs 10 (by decide)).trans r10,
    ?_, stack, alt.trans pg.alt, stream.trans pg.stream⟩
  simpa [forsRoot, forsRootInput, List.flatMap_def, roots, entry.addrReg, entry.digestReg] using root

end RegScript.SLH
