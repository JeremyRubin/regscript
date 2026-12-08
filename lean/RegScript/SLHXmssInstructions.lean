import RegScript.SLHInstructions
import RegScript.SLHPathBinding
import RegScript.SLHLayerState
import RegScript.Obligations

namespace RegScript.SLH
open VM Wire Proof SLH128s

theorem join_xmss (ctx : Context) (frame : ExecFrame) (i : Nat)
    (s t : Machine) (pad : Bytes) (tree : Nat)
    (padEq : s.registers 2 = pad) (padWidth : pad.length = 64)
    (treeEq : s.registers 9 = bigEndian tree 8)
    (run : execInstr ctx (frame.enter i) (.op 174 0x6b [5,2,0x30,9,0x12,0x24]) s = some t) :
    ∃ work, t = {s with work, registers := fun r =>
      if r.val = 11 then addressPrefix pad i tree 2 0 else s.registers r} := by
  have vc : instrVC ctx (frame.enter i) False (.op 174 0x6b [5,2,0x30,9,0x12,0x24])
      (fun st => t = st) s := by rw [instrVC_correct, run]; rfl
  simp (config := {decide := true}) [instrVC, base, Machine.source, Machine.write,
    segments, ExecFrame.enter, padEq, padWidth, treeEq, observe_bind, observe_debit,
    observe_guard, observe.eq_2, units, Nat.sub_sub] at vc
  repeat obtain ⟨_, vc⟩ := vc
  exact ⟨s.work - 13, by simp [addressPrefix, List.append_assoc]; rfl⟩

theorem next_address (ctx : Context) (frame : ExecFrame) (s t : Machine) (tree : Nat)
    (treeEq : s.registers 9 = bigEndian tree 8) (treeBound : tree < 2^54)
    (run : execCode ctx frame [.op 187 0x3a [9,55,9,4], .op 192 0x39 [9,0,55,8]] s = some t) :
    ∃ work, t = {s with work, registers := fun r => if r.val = 9 then bigEndian (tree / 512) 8
      else if r.val = 10 then bigEndian (tree % 512) 4 else s.registers r} := by
  have vc : codeVC ctx frame False [.op 187 0x3a [9,55,9,4], .op 192 0x39 [9,0,55,8]]
      (fun st => t = st) s := by rw [codeVC_correct, run]; rfl
  have b : tree < 256 ^ 8 := by omega
  have hi : tree / 512 < 2^55 := by omega
  simp (config := {decide := true}) [codeVC, instrVC, base, Machine.source, Machine.write,
    treeEq, unsigned_bigEndian _ _ b, observe_bind, observe_debit,
    observe_guard, observe.eq_2, units, Nat.sub_sub, field, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt hi] at vc
  repeat obtain ⟨_, vc⟩ := vc
  exact ⟨_, rfl⟩

private theorem path_funded (ctx : Context) (iter : Option Nat) (s t : Machine)
    (prefixWidth : (s.registers 11).length = 78)
    (run : path ctx iter 13 11 10 9 0x6f 13 s = some t) : 30 ≤ s.work := by
  simp only [path, bind, Option.bind_eq_some_iff] at run
  obtain ⟨p, source, _, _, _, _, paid, debit, _⟩ := run
  have pre : p = s.registers 11 := (Option.some.inj source).symm
  simp [Machine.debit, pre, prefixWidth, blocks, units] at debit
  exact debit.1

theorem xmss_path (ctx : Context) (frame : ExecFrame) (s t : Machine)
    (sig : Bytes) (first leaf : Nat) (sigFits : 16 * (first+9) ≤ sig.length)
    (pre : (s.registers 11).length = 78) (indexEq : s.registers 10 = bigEndian leaf 4)
    (leafBound : leaf < 512) (nodeWidth : (s.registers 13).length = 16)
    (stream : s.stream = sig.drop (16 * first))
    (run : execInstr {ctx with sha256 := Hash.sha256} frame (.op 181 0x7d [11,10,9,0x6f,13]) s = some t) :
    t = {s with
      work := s.work - 31
      stream := sig.drop (16 * (first+9))
      registers := fun r => if r.val = 13 then
        pathFrom (s.registers 11) 0 leaf (s.registers 13) (authPath sig first 9)
        else s.registers r} := by
  have hindex := unsigned_bigEndian leaf 4 (by omega)
  have idx : (s.registers 10).length = 4 := by simp [indexEq]
  have index : unsigned (s.registers 10) = leaf := by rw [indexEq,hindex]
  have full := stream.trans (authPath_stream sig first 9)
  simp only [execInstr, bind, Option.bind_eq_some_iff] at run
  obtain ⟨paid, hd, pathRun⟩ := run
  have pd : paid = {s with work := s.work - 1} := by
    unfold Machine.debit at hd
    split at hd <;> cases hd
    rfl
  change path {ctx with sha256 := Hash.sha256} frame.ordinals.head? 13 11 10 9 0x6f 13 paid = some t at pathRun
  have pw : (paid.registers 11).length = 78 := by rw [pd]; exact pre
  have work := path_funded _ _ paid t pw pathRun
  have ix : unsigned (paid.registers 10) = leaf := by rw [pd]; exact index
  have effect := path_xmss ctx frame.ordinals.head? paid (authPath sig first 9)
    (sig.drop (16 * (first+9))) pw (by rw [pd]; exact idx) (by rw [ix]; omega)
    (by rw [pd]; exact nodeWidth) (by simp [authPath]) (authPath_widths _ _ _ sigFits)
    (by rw [pd]; exact full) work
  have eq := Option.some.inj (pathRun.symm.trans effect)
  rw [eq, ix, pd]
  simp only [Nat.sub_sub, Nat.reduceAdd]

end RegScript.SLH
