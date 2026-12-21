import RegScript.Nano.Arithmetic
import RegScript.ReleaseControl

namespace RegScript.NanoBase.Layout

open Arithmetic ReleaseControl

private def maxDepth (a b : Nat) := if lt a b then b else a

private theorem maxDepth_eq (a b : Nat) : maxDepth a b = max a b := by
  by_cases h : a < b
  · simp [maxDepth, h, Nat.max_eq_right (Nat.le_of_lt h)]
  · simp [maxDepth, h, Nat.max_eq_left (Nat.le_of_not_gt h)]

private def enter (acc d : Depth) : Depth :=
  ⟨maxDepth acc.loops d.loops, maxDepth acc.branches d.branches⟩

/- Fold lexical peaks while visiting the parsed tree. The accumulator
includes the frame of an empty branch or loop body. -/
mutual
  def peakInstr (outer acc : Depth) : Instr → Depth
    | .atom _ _ => acc
    | .loop _ _ body =>
      let d := {outer with loops := add outer.loops 1}
      peaks d (enter acc d) body
    | .branch _ yes no =>
      let d := {outer with branches := add outer.branches 1}
      peaks d (peaks d (enter acc d) yes) no
  def peaks (outer acc : Depth) : List Instr → Depth
    | [] => acc
    | i :: rest => peaks outer (peakInstr outer acc i) rest
end

private theorem bounds_append (a b : List Depth) (acc : Depth) :
    RoutineDepth.bounds (a++b) acc = RoutineDepth.bounds b (RoutineDepth.bounds a acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append,RoutineDepth.bounds,ih]

mutual
  private theorem peakInstr_eq (outer acc : Depth) (i : Instr) :
      peakInstr outer acc i = RoutineDepth.bounds (traceInstr outer i) acc := by
    cases i with
    | atom _ _ => rfl
    | loop _ _ body =>
      simp only [peakInstr,traceInstr,add_eq,peaks_eq _ _ body,RoutineDepth.bounds,enter,maxDepth_eq]
    | branch _ yes no =>
      simp only [peakInstr,traceInstr,add_eq,peaks_eq _ _ yes,peaks_eq _ _ no,
        RoutineDepth.bounds,bounds_append,enter,maxDepth_eq]
  theorem peaks_eq (outer acc : Depth) (code : List Instr) :
      peaks outer acc code = RoutineDepth.bounds (traceList outer code) acc := by
    cases code with
    | nil => rfl
    | cons i rest =>
      simp only [peaks,traceList,peaks_eq _ _ rest,peakInstr_eq _ _ i,bounds_append]
end

private def append (a b : VM.SiteLayout) : VM.SiteLayout :=
  ⟨add a.width b.width, a.index.orElse (fun _ => b.index.map (fun k => add a.width k))⟩

private theorem append_eq (a b : VM.SiteLayout) : append a b = a.append b := by
  simp [append,VM.SiteLayout.append,add_eq]

/- Expanded widths and indices can exceed a machine word in nested
loops. Compute them on the original release instructions in one walk. -/
mutual
  def instrSite (target : Nat) (ords : List Nat) : Instr → VM.SiteLayout
    | .atom off _ => ⟨1, if !lt off target && !lt target off then some 0 else none⟩
    | .branch _ yes no => append ⟨1,none⟩ (append (sites target ords yes) (sites target ords no))
    | .loop last _ body =>
      let inner := sites target ords.tail body
      ⟨mul (add last.toNat 1) inner.width, do
        let index ← inner.index
        let ord ← ords.head?
        return add (mul ord inner.width) index⟩
  def sites (target : Nat) (ords : List Nat) : List Instr → VM.SiteLayout
    | [] => ⟨0,none⟩
    | i::rest => append (instrSite target ords i) (sites target ords rest)
end

mutual
  private theorem instrSite_eq (target : Nat) (ords : List Nat) (i : Instr) :
      instrSite target ords i = VM.instrLayout target ords (layoutInstr i) := by
    cases i with
    | atom off a =>
      have both : (target ≤ off ∧ off ≤ target) ↔ off = target := by omega
      cases a <;> simp [instrSite,layoutInstr,VM.instrLayout,both]
    | branch _ yes no =>
      simp only [instrSite,sites_eq _ _ yes,sites_eq _ _ no,append_eq,layoutInstr,VM.instrLayout]
    | loop _ _ body =>
      simp only [instrSite,sites_eq _ _ body,add_eq,mul_eq,layoutInstr,VM.instrLayout]
  theorem sites_eq (target : Nat) (ords : List Nat) (code : List Instr) :
      sites target ords code = VM.codeLayout target ords (layoutCode code) := by
    cases code with
    | nil => rfl
    | cons i rest =>
      simp only [sites,instrSite_eq _ _ i,sites_eq _ _ rest,layoutCode,VM.codeLayout,append_eq]
end

def siteAt (code : List Instr) (ords : List Nat) (pc : Nat) : Option Nat :=
  (sites pc ords.reverse code).index

theorem siteAt_eq (code : List Instr) (len : Nat) (ords : List Nat) (pc : Nat) :
    siteAt code ords pc = (VM.ExecFrame.mk (layoutCode code) len ords).siteAt pc := by
  simp only [siteAt, VM.ExecFrame.siteAt, sites_eq]

end RegScript.NanoBase.Layout
