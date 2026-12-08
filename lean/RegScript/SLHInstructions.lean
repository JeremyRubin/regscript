import RegScript.SLHPath

namespace RegScript.VM

private theorem length_pathFrom {pre node : Bytes} (level index : Nat) (siblings : List Bytes)
    (hn : node.length = 16) : (SLH128s.pathFrom pre level index node siblings).length = 16 := by
  induction siblings generalizing node level index with
  | nil => exact hn
  | cons s rest ih =>
    rw [SLH128s.pathFrom]
    exact ih _ _ (SLH128s.hash16_length _)

theorem path_fors (ctx : Context) (iter : Option Nat) (st : Machine) (secret : Bytes)
    (siblings : List Bytes) (tail : Bytes)
    (hpre : (st.registers 11).length = 78) (hidx : (st.registers 12).length = 4)
    (hindex : unsigned (st.registers 12) < 256 ^ 4)
    (hsecret : secret.length = 16) (hdepth : siblings.length = 12)
    (hwidth : ∀ s ∈ siblings, s.length = 16)
    (hstream : st.stream = secret ++ (siblings.flatten ++ tail)) (hwork : 42 ≤ st.work)
    (hstack : st.stack.length + st.alt.length < 1000) :
    let pre := st.registers 11
    let index := unsigned (st.registers 12)
    let leaf := SLH128s.hash16 (pre ++ bigEndian 0 4 ++ bigEndian index 4 ++ secret)
    path {ctx with sha256 := Hash.sha256} iter 15 11 12 0x8c 0x6f 0xff st =
      some {st with
        stack := SLH128s.pathFrom pre 0 index leaf siblings :: st.stack
        stream := tail
        work := st.work - 42} := by
  dsimp only
  have hread : ({st with work := st.work - 42} : Machine).read 16 =
      some (secret, {st with stream := siblings.flatten ++ tail, work := st.work - 42}) := by
    simp only [Machine.read, hstream, List.length_append, hsecret, Nat.le_add_right,
      Nat.reduceLeDiff, true_and, ↓reduceIte]
    rw [← hsecret, List.take_left, List.drop_left]
  have hlevels := pathLevels_slh ctx (st.registers 11) 0 (unsigned (st.registers 12))
    (SLH128s.hash16 (st.registers 11 ++ bigEndian 0 4 ++ bigEndian (unsigned (st.registers 12)) 4 ++ secret))
    siblings tail {st with work := st.work - 42} hwidth
  rw [hdepth] at hlevels
  dsimp only at hlevels
  simp only [List.append_assoc] at hlevels
  simp [path, Machine.source, hpre, hidx, hindex, units, blocks, guard, Machine.debit,
    hwork, hread, hlevels, Machine.write, length_pathFrom, hstack]


theorem path_xmss (ctx : Context) (iter : Option Nat) (st : Machine)
    (siblings : List Bytes) (tail : Bytes)
    (hpre : (st.registers 11).length = 78) (hidx : (st.registers 10).length = 4)
    (hindex : unsigned (st.registers 10) < 256 ^ 4) (hnode : (st.registers 13).length = 16)
    (hdepth : siblings.length = 9) (hwidth : ∀ s ∈ siblings, s.length = 16)
    (hstream : st.stream = siblings.flatten ++ tail) (hwork : 30 ≤ st.work) :
    let root := SLH128s.pathFrom (st.registers 11) 0 (unsigned (st.registers 10)) (st.registers 13) siblings
    path {ctx with sha256 := Hash.sha256} iter 13 11 10 9 0x6f 13 st =
      some {st with
        registers := fun r => if r.val = 13 then root else st.registers r
        stream := tail
        work := st.work - 30} := by
  dsimp only
  have levels := pathLevels_slh ctx (st.registers 11) 0 (unsigned (st.registers 10))
    (st.registers 13) siblings tail {st with work := st.work - 30} hwidth
  rw [hdepth] at levels
  dsimp only at levels
  simp [path, Machine.source, hpre, hidx, hindex, hnode, guard, units, blocks, Machine.debit,
    hwork, hstream, levels, Machine.write, length_pathFrom]

private theorem length_chainFrom {pre node : Bytes} (first rounds : Nat)
    (h : node.length = 16) : (SLH128s.chainFrom pre first rounds node).length = 16 := by
  induction rounds generalizing first node with
  | zero => exact h
  | succ rounds ih => rw [SLH128s.chainFrom]; exact ih _ (SLH128s.hash16_length _)

/-- Operand work for one WOTS+ CHAIN after charging dispatch. A nonempty
chain pays for one full block of the reusable prefix and one block per round. -/
def wotsChainWork (first : Nat) : Nat :=
  4 + (if 15 - first = 0 then 0 else 1 + (15 - first))

theorem chain_wots (ctx : Context) (i : Nat) (st : Machine)
    (hpre : (st.registers 11).length = 81) (hstate : (st.registers 6).length = 16)
    (hstart : (st.registers 0).length ≤ 8) (hdigit : unsigned (st.registers 0) ≤ 15)
    (hwork : wotsChainWork (unsigned (st.registers 0)) ≤ st.work)
    (hstack : st.stack.length + st.alt.length < 1000) :
    let first := unsigned (st.registers 0)
    let pre := st.registers 11 ++ [UInt8.ofNat i]
    chain {ctx with sha256 := Hash.sha256} (some i) 15 6 0 15 0x6f 2 [11,48] st =
      some {st with
        stack := SLH128s.chainFrom pre first (15 - first) (st.registers 6) :: st.stack
        work := st.work - wotsChainWork first} := by
  dsimp only
  have enough : 4 ≤ st.work := by unfold wotsChainWork at hwork; omega
  have vone : 1 ≤ st.work := by omega
  have vtwo : 1 ≤ st.work - 1 := by omega
  have parsed : segments st (some i) 2 [11,48] =
      some ([st.registers 11, [UInt8.ofNat i]], {st with work := st.work - 2}) := by
    simp [segments, Machine.source, Machine.debit, units, guard, vone, vtwo, Nat.sub_sub]
  simp only [chain, Machine.source, UInt8.toNat_ofNat]
  simp [hstate, hstart, hdigit, guard, parsed, hpre, units, blocks, chainRounds_slh,
    Machine.debit, Machine.write, length_chainFrom]
  unfold wotsChainWork at hwork ⊢
  by_cases z : 15 - unsigned (st.registers 0) = 0
  · have canPay : 2 ≤ st.work - 2 := by omega
    simp [z, canPay, hstack, Nat.sub_sub]
  · have canPay : 3 + (15 - unsigned (st.registers 0)) ≤ st.work - 2 := by
      simp [z] at hwork
      omega
    simp [z, canPay, hstack, Nat.sub_sub]
    omega

end RegScript.VM

namespace RegScript.SLH128s

/-- The signature bytes at an authentication path consist of its
consecutive siblings followed by the rest of the signature. -/
theorem authPath_stream (sig : Bytes) (first height : Nat) :
    sig.drop (16 * first) =
      (authPath sig first height).flatten ++ sig.drop (16 * (first + height)) := by
  induction height with
  | zero => simp [authPath]
  | succ n ih =>
    rw [ih]
    simp only [authPath, List.range_succ, List.map_append, List.flatten_append,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
    congr 1
    have later : 16 * (first + (n+1)) = 16 * (first+n) + 16 := by omega
    rw [later, ← List.drop_drop]
    exact (List.take_append_drop ..).symm

end RegScript.SLH128s
