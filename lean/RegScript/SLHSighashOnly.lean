import RegScript.SLHWire

namespace RegScript.SLH
open VM Wire

mutual
  def sighashCalls : List Instr → List (Nat × Bytes)
    | [] => []
    | i :: rest => instrSighashCalls i ++ sighashCalls rest
  def instrSighashCalls : Instr → List (Nat × Bytes)
    | .op pos hdr args => if hdr.toNat / 16 = 13 then [(pos,args)] else []
    | .loop _ _ body => sighashCalls body
    | .branch _ yes no => sighashCalls yes ++ sighashCalls no
end

/-- Inspecting every instruction and nested loop finds the single SIGHASH
at byte 56, with its single zero flag byte. -/
theorem single_sighash (k : Bytes) : sighashCalls (code k) = [(56,[0])] := by
  simp (config := {decide := true}) [code, prelude, layerBody, forsBody, wotsBody,
    forsCompress, compareRoot, sighashCalls, instrSighashCalls]

private theorem hashN_eq (a b : Context) (sha : a.sha256 = b.sha256) (n : Nat) (v : Bytes) :
    hashN a n v = hashN b n v := by simp only [hashN, sha]

private theorem chains_eq (a b : Context) (sha : a.sha256 = b.sha256) (pre : Bytes)
    (width n first rounds : Nat) (v : Bytes) :
    chainRounds a pre width n first rounds v = chainRounds b pre width n first rounds v := by
  induction rounds generalizing first v with
  | zero => rfl
  | succ r ih => simp only [chainRounds, hashN_eq a b sha, ih]

private theorem paths_eq (a b : Context) (sha : a.sha256 = b.sha256) (pre : Bytes)
    (width n level idx depth : Nat) (v : Bytes) (s : Machine) :
    pathLevels a pre width n level idx depth v s = pathLevels b pre width n level idx depth v s := by
  induction depth generalizing level idx v s with
  | zero => rfl
  | succ r ih => simp only [pathLevels, hashN_eq a b sha, ih]

private theorem base_nodigest (a b : Context) (sha : a.sha256 = b.sha256)
    (pos : Nat) (iter : Option Nat) (hdr : UInt8) (args : Bytes) (st : Machine)
    (nop : hdr.toNat / 16 ≠ 13) : base a pos iter hdr args st = base b pos iter hdr args st := by
  unfold base
  split <;> first | rfl | contradiction |
    simp only [path, chain, hashN_eq a b sha, chains_eq a b sha, paths_eq a b sha]

mutual
  private def digestFreeCode : List Instr → Bool
    | [] => true
    | i :: rest => digestFreeInstr i && digestFreeCode rest
  private def digestFreeInstr : Instr → Bool
    | .op _ hdr _ => hdr.toNat / 16 != 11 && hdr.toNat / 16 != 13
    | .loop _ _ body => digestFreeCode body
    | .branch .. => false
end

mutual
  private theorem code_nodigest (a b : Context) (sha : a.sha256 = b.sha256)
      (frame : ExecFrame) (ops : List Instr) (s : Machine) (free : digestFreeCode ops = true) :
      execCode a frame ops s = execCode b frame ops s := by
    cases ops with
    | nil => rfl
    | cons i rest =>
      obtain ⟨hi,hr⟩ := Bool.and_eq_true_iff.mp free
      simp only [execCode, instr_nodigest a b sha frame i s hi]
      congr 1
      funext t
      exact code_nodigest a b sha frame rest t hr

  private theorem instr_nodigest (a b : Context) (sha : a.sha256 = b.sha256)
      (frame : ExecFrame) (i : Instr) (s : Machine) (free : digestFreeInstr i = true) :
      execInstr a frame i s = execInstr b frame i s := by
    cases i with
    | op pos hdr args =>
      simp only [digestFreeInstr, Bool.and_eq_true, bne_iff_ne] at free
      simp only [execInstr, if_neg free.1, base_nodigest a b sha pos _ _ _ _ free.2]
    | loop n len body =>
      have same : (fun j => execCode a (frame.enter j) body) = (fun j => execCode b (frame.enter j) body) := by
        funext j t
        exact code_nodigest a b sha (frame.enter j) body t free
      simp only [execInstr, same]
    | branch => exact Bool.noConfusion free
end

private theorem sole_default (a b : Context) (sha : a.sha256 = b.sha256)
    (msg : a.sighash 0xffffffff 0 = b.sighash 0xffffffff 0)
    (frame : ExecFrame) (left right : List Instr) (s : Machine) (lf : digestFreeCode left = true)
    (rf : digestFreeCode right = true) :
    execCode a frame (left ++ .op 56 0xd7 [0] :: right) s =
      execCode b frame (left ++ .op 56 0xd7 [0] :: right) s := by
  rw [execCode_append, execCode_append b, code_nodigest a b sha frame left s lf]
  cases h : execCode b frame left s with
  | none => rfl
  | some st =>
    have sig : execInstr a frame (.op 56 0xd7 [0]) st = execInstr b frame (.op 56 0xd7 [0]) st := by
      simp only [execInstr]
      cases hd : st.debit 1 with
      | none => rfl
      | some paid =>
        change base a 56 frame.ordinals.head? 0xd7 [0] paid = base b 56 frame.ordinals.head? 0xd7 [0] paid
        simp [base, hashType, codePosition, msg]
    change ((execInstr a frame (.op 56 0xd7 [0]) st).bind (execCode a frame right)) =
      ((execInstr b frame (.op 56 0xd7 [0]) st).bind (execCode b frame right))
    rw [sig]
    cases execInstr b frame (.op 56 0xd7 [0]) st with
    | none => rfl
    | some t => exact code_nodigest a b sha frame right t rf

/-- The transaction enters this leaf through SIGHASH_DEFAULT at its initial
signature site. The complete result includes the budget remaining on success. -/
theorem sighash_only (a b : Context) (k w : Bytes) (hk : k.length = 32) (funds : Nat)
    (sha : a.sha256 = b.sha256) (msg : a.sighash 0xffffffff 0 = b.sighash 0xffffffff 0) :
    evalLeaf a (program k) w funds = evalLeaf b (program k) w funds := by
  let left := (prelude k).take 7
  let right := (code k).drop 8
  have split : code k = left ++ .op 56 0xd7 [0] :: right := rfl
  have before : digestFreeCode left = true := rfl
  have after : digestFreeCode right = true := rfl
  let frame := ExecFrame.start (program k) (code k)
  let s : Machine := {stream := w, work := funds}
  have same := sole_default a b sha msg frame left right s before after
  rw [← split] at same
  simp only [evalLeaf, scan_program k hk]
  exact congrArg (fun result : Option Machine => result.bind finish) same

end RegScript.SLH
