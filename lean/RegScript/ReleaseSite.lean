import RegScript.ReleaseControl
import RegScript.WireLayout

namespace RegScript.ReleaseSite
open VM ReleaseControl
open Walker (layout_snoc append_assoc append_empty empty_append)

/-- Rescan immutable main bytes for the signature site. All regular,
bank, routine and BATCH headers occupy one layout position. -/
def range (d : Directory) (target : Nat) (ords : List Nat) :
    Nat → Nat → Depth → Bytes → SiteLayout → Option SiteLayout
  | _, _, _, [], acc => some acc
  | 0, _, _, _::_, _ => none
  | fuel+1, pc, depth, hdr::tail, acc => do
    match ← frame d false depth.loops hdr tail with
    | .special _ rest =>
      let here := acc.append ⟨1,if pc = target then some 0 else none⟩
      range d target ords fuel (pc+1+tail.length-rest.length) depth rest here
    | .ordinary (.op args rest) =>
      let here := acc.append ⟨1,if pc = target then some 0 else none⟩
      range d target ords fuel (pc+1+args.length) depth rest here
    | .ordinary .success => none
    | .ordinary (.loop count body rest) =>
      guard (depth.loops < RoutineDepth.repeatLimit)
      let sub ← range d target ords.tail fuel (pc+3) {depth with loops := depth.loops+1} body ⟨0,none⟩
      let idx := do
        let rel ← sub.index
        let copy ← ords.head?
        return copy*sub.width + rel
      range d target ords fuel (pc+3+body.length) depth rest
        (acc.append ⟨(count.toNat+1)*sub.width,idx⟩)
    | .ordinary (.branch _ n yes no rest) =>
      guard (depth.branches < RoutineDepth.conditionalLimit)
      let inner := {depth with branches := depth.branches+1}
      let a ← range d target ords fuel (pc+n) inner yes (acc.append ⟨1,none⟩)
      let b ← range d target ords fuel (pc+n+yes.length) inner no a
      range d target ords fuel (pc+n+yes.length+no.length) depth rest b

private theorem layout_append (xs ys : List Instr) :
    layoutCode (xs++ys) = layoutCode xs ++ layoutCode ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [layoutCode,ih]

private theorem snoc (pc : Nat) (ords : List Nat) (rev : List Instr) (i : Instr) :
    codeLayout pc ords (layoutCode (i::rev).reverse) =
      (codeLayout pc ords (layoutCode rev.reverse)).append (instrLayout pc ords (layoutInstr i)) := by
  rw [List.reverse_cons,layout_append]
  exact layout_snoc _ _ _ _

private theorem atom_layout (off target : Nat) (ords : List Nat) (a : Atom) :
    instrLayout target ords (layoutInstr (.atom off a)) = ⟨1,if off=target then some 0 else none⟩ := by
  cases a <;> rfl

set_option linter.unusedSimpArgs false in
theorem range_eq (d : Directory) (target : Nat) (fuel pc : Nat) (depth : Depth)
    (wire : Bytes) (rev code : List Instr) (ords : List Nat) (acc : SiteLayout)
    (parsed : scanRange d false fuel pc depth wire rev = .code code) :
    range d target ords fuel pc depth wire (acc.append (codeLayout target ords (layoutCode rev.reverse))) =
      some (acc.append (codeLayout target ords (layoutCode code))) := by
  induction fuel generalizing pc depth wire rev code ords acc with
  | zero =>
    cases wire with
    | nil => cases parsed; rfl
    | cons => cases parsed
  | succ fuel ih =>
    cases wire with
    | nil => cases parsed; rfl
    | cons hdr tail =>
      simp only [scanRange] at parsed
      simp only [range]
      cases read : frame d false depth.loops hdr tail with
      | none => rw [read] at parsed; cases parsed
      | some fr =>
        rw [read] at parsed
        simp only [bind,Option.bind_some]
        cases fr with
        | special a rest =>
          simpa only [snoc,atom_layout,append_assoc] using ih _ _ _ _ _ ords acc parsed
        | ordinary fr => cases fr with
          | success => cases parsed
          | op args rest =>
            simpa only [snoc,atom_layout,append_assoc] using ih _ _ _ _ _ ords acc parsed
          | loop last body rest =>
            dsimp only at parsed ⊢
            split at parsed <;> try contradiction
            rename_i room
            have space : depth.loops < RoutineDepth.repeatLimit := by omega
            simp only [guard,space,if_true,pure,Option.bind_some]
            let inner := {depth with loops := depth.loops+1}
            cases sub : scanRange d false fuel (pc+3) inner body [] with
            | invalid | success => rw [show {depth with loops := depth.loops+1} = inner from rfl,sub] at parsed; cases parsed
            | code xs =>
              rw [show {depth with loops := depth.loops+1} = inner from rfl,sub] at parsed
              have hit := ih _ _ _ _ _ ords.tail ⟨0,none⟩ sub
              simp only [List.reverse_nil,layoutCode,codeLayout,append_empty,empty_append] at hit
              rw [show {depth with loops := depth.loops+1} = inner from rfl,hit]
              simpa only [snoc,layoutInstr,instrLayout,append_assoc,bind,pure,Option.bind_some] using
                ih _ _ _ _ _ ords acc parsed
          | branch sel n yes no rest =>
            dsimp only at parsed ⊢
            split at parsed <;> try contradiction
            rename_i room
            have space : depth.branches < RoutineDepth.conditionalLimit := by omega
            simp only [guard,space,if_true,pure,Option.bind_some]
            let inner := {depth with branches := depth.branches+1}
            let pre := (acc.append (codeLayout target ords (layoutCode rev.reverse))).append ⟨1,none⟩
            cases left : scanRange d false fuel (pc+n) inner yes [] with
            | invalid | success => rw [show {depth with branches := depth.branches+1} = inner from rfl,left] at parsed; cases parsed
            | code xs =>
              rw [show {depth with branches := depth.branches+1} = inner from rfl,left] at parsed
              have hit := ih _ _ _ _ _ ords pre left
              simp only [List.reverse_nil,layoutCode,codeLayout,append_empty] at hit
              rw [show {depth with branches := depth.branches+1} = inner from rfl,hit]
              cases right : scanRange d false fuel (pc+n+yes.length) inner no [] with
              | invalid | success => rw [right] at parsed; cases parsed
              | code ys =>
                rw [right] at parsed
                have hit' := ih _ _ _ _ _ ords (pre.append (codeLayout target ords (layoutCode xs))) right
                simp only [List.reverse_nil,layoutCode,codeLayout,append_empty] at hit'
                simp only [Option.bind_some,hit']
                simpa only [snoc,layoutInstr,instrLayout,append_assoc,pre] using
                  ih _ _ _ _ _ ords acc parsed

def siteAt (d : Directory) (ords : List Nat) (offset : Nat) : Option Nat := do
  let l ← range d offset ords.reverse d.main.length 0 ⟨0,0⟩ d.main ⟨0,none⟩
  l.index

theorem siteAt_eq (d : Directory) (code : List Instr) (parsed : scan d false d.main = .code code)
    (ords : List Nat) (pc : Nat) :
    siteAt d ords pc = (ExecFrame.mk (layoutCode code) d.main.length ords).siteAt pc := by
  have h := range_eq d pc d.main.length 0 ⟨0,0⟩ d.main [] code ords.reverse ⟨0,none⟩ parsed
  simp only [List.reverse_nil,layoutCode,codeLayout,empty_append] at h
  simp [siteAt,h,ExecFrame.siteAt]

end RegScript.ReleaseSite
