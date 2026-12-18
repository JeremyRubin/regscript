import RegScript.CSourceReleaseReplay
import RegScript.ReleaseSiteFocus

namespace RegScript.ReleaseSite
open ReleaseControl

def asks (h : UInt8) (args : Bytes) : Prop := h.toNat/16 = 11 ∧ args.head? = some 0x1b

private theorem sameArm (host : ReleaseMachine.Host) (other : List Nat → Nat → Option Nat)
    (os : List Nat) (op : UInt8) (dst : Nat) (arm : CSource.ReleaseRoute.Arm) :
    ReleaseMachine.runArm false {host with siteAt := other} os op dst arm =
      ReleaseMachine.runArm false host os op dst arm := by
  cases arm <;> rfl

private theorem sameBase (host : ReleaseMachine.Host) (other : List Nat → Nat → Option Nat)
    (os : Option Nat) (dst : Nat) (arm : CSource.BaseExec.Target) :
    ReleaseMachine.baseTarget false {host with siteAt := other} os dst arm =
      ReleaseMachine.baseTarget false host os dst arm := by
  cases arm with
  | helper a => cases a <;> rfl
  | _ => rfl

theorem ordinary_site (host : ReleaseMachine.Host) (other : List Nat → Nat → Option Nat)
    (os : List Nat) (pc : Nat) (h : UInt8) (args : Bytes)
    (whenAsked : asks h args → other os pc = host.siteAt os pc) :
    ReleaseMachine.sourceOrdinary {host with siteAt := other} os pc h args =
      ReleaseMachine.sourceOrdinary host os pc h args := by
  rw [ReleaseMachine.sourceOrdinary_eq,ReleaseMachine.sourceOrdinary_eq]
  unfold ReleaseMachine.ordinary ReleaseMachine.execute
  by_cases pol : (ReleaseMachine.family h).val = 11
  · simp only [pol, if_true, Bool.false_eq_true,if_false]
    funext s
    cases args with
    | nil => rfl
    | cons kind rest =>
      change (ReleaseMachine.framed (ReleaseMachine.policy _ os pc _) (kind::rest) s) = _
      by_cases yes : kind = 0x1b
      · subst kind
        have eq := whenAsked ⟨pol,rfl⟩
        have sel : ReleaseMachine.selectSite false {host with siteAt := other} os pc =
            ReleaseMachine.selectSite false host os pc := by simp only [ReleaseMachine.selectSite,eq]
        simp only [ReleaseMachine.framed,ReleaseMachine.policy,StateT.run,StateT.bind,ReleaseMachine.codeByte,
          bind,pure,Option.bind_some,if_true,sel]
      · simp only [ReleaseMachine.framed,ReleaseMachine.policy,StateT.run,StateT.bind,ReleaseMachine.codeByte,
          bind,pure,Option.bind_some,yes,if_false,sameArm]
  · simp only [pol,if_false,Bool.false_eq_true,sameBase]

def Agrees (a b : List Nat → Nat → Option Nat) (os : List Nat) (pc : Nat) : Atom → Prop
  | .ordinary h args => asks h args → a os pc = b os pc
  | _ => True

/-- Equality only at the headers encountered in a particular instruction
list. A REPEAT supplies a byte ordinal within its encoded visit range. -/
inductive Sites (q : List Nat → Nat → Atom → Prop) : List Nat → List Instr → Prop where
  | nil (os) : Sites q os []
  | atom {os pc a rest} (ok : q os pc a) (tail : Sites q os rest) : Sites q os (.atom pc a::rest)
  | branch {os yes no rest} (sel) (y : Sites q os yes) (n : Sites q os no) (tail : Sites q os rest) :
      Sites q os (.branch sel yes no::rest)
  | loop {os n body rest} (size) (b : ∀ o, o ≤ n.toNat → Sites q (o::os) body)
      (tail : Sites q os rest) : Sites q os (.loop n size body::rest)

theorem Sites.append {q os xs ys} (first : Sites q os xs) (last : Sites q os ys) : Sites q os (xs++ys) := by
  induction first with
  | nil => exact last
  | atom h _ ih => exact .atom h (ih last)
  | branch sel h n _ _ _ ih => exact .branch sel h n (ih last)
  | loop size b _ _ ih => exact .loop size b (ih last)

private theorem fold_eq (xs : List Nat) (f g : σ → Nat → Option σ)
    (agree : ∀ o ∈ xs, ∀ s, f s o = g s o) (s : σ) : xs.foldlM f s = xs.foldlM g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons o xs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,agree o (by simp)]
    congr 1
    funext u
    exact ih (fun o h => agree o (by simp [h])) u

theorem Sites.exec {host : ReleaseMachine.Host} {other : List Nat → Nat → Option Nat} {os xs}
    (cert : Sites (Agrees other host.siteAt) os xs) (call : Invoke ReleaseMachine.State)
    (ifs : Nat) (s : ReleaseMachine.State) :
    execList (ReleaseReplay.sourceEffects {host with siteAt := other}) call os ifs s xs =
      execList (ReleaseReplay.sourceEffects host) call os ifs s xs := by
  let p := ReleaseReplay.sourceEffects {host with siteAt := other}
  let q := ReleaseReplay.sourceEffects host
  change execList p call os ifs s xs = execList q call os ifs s xs
  induction cert generalizing ifs s with
  | nil => simp only [execList]
  | @atom os pc a rest good _ ih =>
    have head (st : ReleaseMachine.State) : runAtom p call os ifs pc st a = runAtom q call os ifs pc st a := by
      cases a with
      | ordinary h args => exact congrFun (ordinary_site host other os pc h args good) st
      | _ => simp only [runAtom] <;> rfl
    simp only [execList,execInstr]
    have ex : (p.debit 1 s).bind (fun u => runAtom p call os ifs pc (p.dispatch u) a) =
        (q.debit 1 s).bind (fun u => runAtom q call os ifs pc (q.dispatch u) a) := by simp only [head]; rfl
    simp only [bind,ex,ih]
  | @branch os yes no rest sel _ _ _ iy ino it =>
    have head : execInstr p call os ifs s (.branch sel yes no) = execInstr q call os ifs s (.branch sel yes no) := by
      unfold execInstr
      simp only [iy,ino]
      rfl
    simp only [execList,head,it]
  | @loop os n body rest size b tail ib it =>
    have head : execInstr p call os ifs s (.loop n size body) = execInstr q call os ifs s (.loop n size body) := by
      unfold execInstr
      have folds (u : ReleaseMachine.State) :
          (List.range (n.toNat+1)).foldlM (fun st o => execList p call (o::os) ifs st body) u =
          (List.range (n.toNat+1)).foldlM (fun st o => execList q call (o::os) ifs st body) u :=
        fold_eq _ _ _ (fun o h st => ib o (by have := List.mem_range.mp h; omega) ifs st) u
      simp only [folds]
      rfl
    simp only [execList,head,it]

end RegScript.ReleaseSite
