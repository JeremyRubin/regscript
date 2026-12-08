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
    (iter : Option Nat) (hdr : UInt8) (args : Bytes) (st : Machine)
    (nop : hdr.toNat / 16 ≠ 13) : base a iter hdr args st = base b iter hdr args st := by
  unfold base
  split <;> first | rfl | contradiction |
    simp only [path, chain, hashN_eq a b sha, chains_eq a b sha, paths_eq a b sha]

private theorem paid_site {s t : Machine} {cost : Nat} (h : s.debit cost = some t) : t.site = s.site := by
  unfold Machine.debit at h
  split at h <;> cases h
  rfl

private theorem read_site {s t : Machine} {n : Nat} {v : Bytes} (h : s.read n = some (v,t)) :
    t.site = s.site := by
  unfold Machine.read at h
  split at h <;> cases h
  rfl

private theorem write_site {s t : Machine} {dst : Nat} {v : Bytes} (h : s.write dst v = some t) :
    t.site = s.site := by
  simp only [Machine.write, guard, pure, bind, failure, Alternative.failure, Option.bind] at h
  split at h <;> try contradiction
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

private theorem grouped_site {s t : Machine} {iter : Option Nat} {count : UInt8} {selectors : Bytes}
    {parts : List Bytes} (run : segments s iter count selectors = some (parts,t)) : t.site = s.site := by
  simp only [segments, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at run
  obtain ⟨_, _, ready, hready, _, _, final, hfinal, _, rfl⟩ := run
  exact (paid_site hfinal).trans (paid_site hready)

private def prefixFamily (hdr : UInt8) : Bool := [0,1,3,12].contains (hdr.toNat / 16)

private theorem prefix_base_site {ctx : Context} {iter : Option Nat} {hdr : UInt8} {args : Bytes}
    {s t : Machine} (allowed : prefixFamily hdr = true) (run : base ctx iter hdr args s = some t) :
    t.site = s.site := by
  unfold prefixFamily at allowed
  unfold base at run
  split at run
  all_goals try (rename_i eq; rw [eq] at allowed; exact False.elim (Bool.noConfusion allowed))
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, ⟨_, middle⟩, read, write⟩ := run
    exact (write_site write).trans (read_site read)
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, ⟨_, grouped⟩, groups, _, _, paid, charge, _, _, write⟩ := run
    exact (write_site write).trans ((paid_site charge).trans (grouped_site groups))
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, run⟩ := run
    split at run <;> simp only [Option.bind_eq_some_iff] at run
    all_goals obtain ⟨_, _, _, _, _, charge, write⟩ := run
    all_goals exact (write_site write).trans (paid_site charge)
  · simp only [bind, Option.bind_eq_some_iff] at run
    obtain ⟨_, _, run⟩ := run
    split at run
    · split at run
      · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at run
        obtain ⟨_, _, _, _, _, charge, _, _, rfl⟩ := run
        exact paid_site charge
      · contradiction
    · simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at run
      obtain ⟨_, _, _, _, _, charge, _, _, rfl⟩ := run
      exact paid_site charge
  · contradiction


private def setupOp : Instr → Bool
  | .op _ hdr _ => hdr.toNat / 16 != 11 && prefixFamily hdr
  | _ => false

private theorem setup_site (ctx : Context) (frame : ExecFrame) (setup : List Instr)
    (allowed : setup.all setupOp = true) (s t : Machine)
    (run : execCode ctx frame setup s = some t) : t.site = s.site := by
  induction setup generalizing s with
  | nil => cases run; rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    simp only [execCode, Option.bind_eq_some_iff] at run
    obtain ⟨next,step,tail⟩ := run
    rw [ih allowed.2 _ tail]
    cases op with
    | branch => exact Bool.noConfusion allowed.1
    | loop => exact Bool.noConfusion allowed.1
    | op offset hdr args =>
      have flags := allowed.1
      simp only [setupOp, Bool.and_eq_true, bne_iff_ne] at flags
      simp only [execInstr, if_neg flags.1, bind, Option.bind_eq_some_iff] at step
      obtain ⟨paid, debit, eval⟩ := step
      exact (prefix_base_site flags.2 eval).trans (paid_site debit)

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
      simp only [execInstr, if_neg free.1, base_nodigest a b sha _ _ _ _ free.2]
    | loop n len body =>
      have same : (fun j => execCode a (frame.enter j) body) = (fun j => execCode b (frame.enter j) body) := by
        funext j t
        exact code_nodigest a b sha (frame.enter j) body t free
      simp only [execInstr, same]
    | branch => exact Bool.noConfusion free
end

private theorem sole_default (a b : Context) (sha : a.sha256 = b.sha256)
    (msg : a.sighash 0xffffffff 0 = b.sighash 0xffffffff 0)
    (frame : ExecFrame) (left right : List Instr) (s : Machine) (s0 : s.site = 0xffffffff)
    (leftSites : left.all setupOp = true) (lf : digestFreeCode left = true)
    (rf : digestFreeCode right = true) :
    execCode a frame (left ++ .op 56 0xd7 [0] :: right) s =
      execCode b frame (left ++ .op 56 0xd7 [0] :: right) s := by
  rw [execCode_append, execCode_append b, code_nodigest a b sha frame left s lf]
  cases h : execCode b frame left s with
  | none => rfl
  | some st =>
    have site := (setup_site b frame left leftSites s st h).trans s0
    have sig : execInstr a frame (.op 56 0xd7 [0]) st = execInstr b frame (.op 56 0xd7 [0]) st := by
      simp only [execInstr]
      cases hd : st.debit 1 with
      | none => rfl
      | some paid =>
        have hp := (paid_site hd).trans site
        change base a frame.ordinals.head? 0xd7 [0] paid = base b frame.ordinals.head? 0xd7 [0] paid
        cases hd' : paid.debit 25 with
        | none => simp [base, hd']
        | some t =>
          have ht := (paid_site hd').trans hp
          simp [base, hd', ht, msg]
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
  have sites : left.all setupOp = true := rfl
  have before : digestFreeCode left = true := rfl
  have after : digestFreeCode right = true := rfl
  let frame := ExecFrame.start (program k) (code k)
  let s : Machine := {stream := w, work := funds}
  have same := sole_default a b sha msg frame left right s rfl sites before after
  rw [← split] at same
  simp only [evalLeaf, scan_program k hk]
  exact congrArg (fun result : Option Machine => result.bind finish) same

end RegScript.SLH
