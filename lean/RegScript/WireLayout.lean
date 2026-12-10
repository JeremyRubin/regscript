import RegScript.Preflight
import RegScript.SignatureSite

namespace RegScript.Walker
open VM Wire

private theorem append_assoc (a b c : SiteLayout) :
    (a.append b).append c = a.append (b.append c) := by
  obtain ⟨x, xi⟩ := a
  obtain ⟨y, yi⟩ := b
  obtain ⟨z, zi⟩ := c
  cases xi <;> cases yi <;> cases zi <;> simp [SiteLayout.append, Nat.add_assoc]

private theorem append_empty (a : SiteLayout) : a.append ⟨0, none⟩ = a := by
  obtain ⟨n, idx⟩ := a
  cases idx <;> rfl

private theorem empty_append (a : SiteLayout) : (SiteLayout.mk 0 none).append a = a := by
  obtain ⟨n, idx⟩ := a
  cases idx <;> simp [SiteLayout.append]

private theorem layout_snoc (target : Nat) (ords : List Nat) (pre : List Instr) (i : Instr) :
    codeLayout target ords (pre ++ [i]) =
      (codeLayout target ords pre).append (instrLayout target ords i) := by
  induction pre with
  | nil => simp only [List.nil_append, codeLayout, append_empty, empty_append]
  | cons a tail ih => simp only [List.cons_append, codeLayout, ih, append_assoc]

/-- Walk physical byte ranges once, carrying the expanded width of the prefix.
A nested REPEAT contributes the width of all copies. Its active ordinal selects
which copy contains the requested site. -/
private def layoutRange (target : Nat) (ords : List Nat) (fuel pc ifDepth loopDepth : Nat)
    (wire : Bytes) (acc : SiteLayout) : Option SiteLayout :=
  match wire, fuel with
  | [], _ => some acc
  | _ :: _, 0 => none
  | header :: tail, fuel + 1 =>
    match decodeFrame header tail with
    | none | some .success => none
    | some (.op args rest) =>
      let found : SiteLayout := ⟨1, if pc = target then some 0 else none⟩
      layoutRange target ords fuel (pc + 1 + args.length) ifDepth loopDepth rest (acc.append found)
    | some (.loop count body rest) =>
      if loopDepth ≥ 4 then none else do
        let start := pc + 3
        let inner ← layoutRange target ords.tail fuel start ifDepth (loopDepth + 1) body ⟨0, none⟩
        let index := do
          let rel ← inner.index
          let copy ← ords.head?
          return copy * inner.width + rel
        let copies : SiteLayout := ⟨(count.toNat + 1) * inner.width, index⟩
        layoutRange target ords fuel (start + body.length) ifDepth loopDepth rest (acc.append copies)
    | some (.branch _ headerBytes yes no rest) =>
      if ifDepth ≥ 32 then none else do
        let yesStart := pc + headerBytes
        let noStart := yesStart + yes.length
        let left ← layoutRange target ords fuel yesStart (ifDepth + 1) loopDepth yes
          (acc.append ⟨1, none⟩)
        let right ← layoutRange target ords fuel noStart (ifDepth + 1) loopDepth no left
        layoutRange target ords fuel (noStart + no.length) ifDepth loopDepth rest right

private def scannedLayout (target : Nat) (ords : List Nat) : ScanResult → Option SiteLayout
  | .program code => some (codeLayout target ords code)
  | .malformed | .success => none

private theorem layoutRange_correct (fuel pc idepth ldepth target : Nat) (ords : List Nat)
    (wire : Bytes) (rev : List Instr) (acc : SiteLayout) :
    layoutRange target ords fuel pc idepth ldepth wire
      (acc.append (codeLayout target ords rev.reverse)) =
      (scannedLayout target ords (scanRange fuel pc idepth ldepth wire rev)).map acc.append := by
  induction fuel generalizing pc idepth ldepth wire rev ords acc with
  | zero => cases wire <;> rfl
  | succ fuel ih =>
    cases wire with
    | nil => rfl
    | cons header tail =>
      simp only [layoutRange, decodeFrame_eq, scanRange]
      cases e : Wire.frame header tail with
      | none => rfl
      | some fr =>
        cases fr with
        | success => rfl
        | op args rest =>
          have step := ih (pc + 1 + args.length) idepth ldepth ords rest
            (.op pc header args :: rev) acc
          simpa only [List.reverse_cons, layout_snoc, instrLayout, append_assoc] using step
        | loop count body rest =>
          by_cases limit : ldepth ≥ 4
          · simp [limit, scannedLayout]
          · simp only [limit, if_false]
            have bodyRun := ih (pc + 3) idepth (ldepth + 1) ords.tail body [] ⟨0, none⟩
            simp only [List.reverse_nil, codeLayout, append_empty] at bodyRun
            rw [bodyRun]
            cases scanBody : scanRange fuel (pc + 3) idepth (ldepth + 1) body [] with
            | malformed | success => rfl
            | program code =>
              simp only [scannedLayout, Option.map_some, empty_append, bind, Option.bind]
              have step := ih (pc + 3 + body.length) idepth ldepth ords rest
                (.loop count body.length code :: rev) acc
              simpa only [List.reverse_cons, layout_snoc, instrLayout, append_assoc,
                scannedLayout, bind, Option.bind] using step
        | branch sel n yes no rest =>
          by_cases limit : idepth ≥ 32
          · simp [limit, scannedLayout]
          · simp only [limit, if_false]
            let pre := (acc.append (codeLayout target ords rev.reverse)).append ⟨1, none⟩
            have yesRun := ih (pc + n) (idepth + 1) ldepth ords yes [] pre
            simp only [List.reverse_nil, codeLayout, append_empty] at yesRun
            rw [yesRun]
            cases scanYes : scanRange fuel (pc + n) (idepth + 1) ldepth yes [] with
            | malformed | success => rfl
            | program yesCode =>
              simp only [scannedLayout, Option.map_some, bind, Option.bind]
              have noRun := ih (pc + n + yes.length) (idepth + 1) ldepth ords no []
                (pre.append (codeLayout target ords yesCode))
              simp only [List.reverse_nil, codeLayout, append_empty] at noRun
              rw [noRun]
              cases scanNo : scanRange fuel (pc + n + yes.length) (idepth + 1) ldepth no [] with
              | malformed | success => rfl
              | program noCode =>
                simp only [scannedLayout, Option.map_some]
                have step := ih (pc + n + yes.length + no.length) idepth ldepth ords rest
                  (.branch sel yesCode noCode :: rev) acc
                simpa only [List.reverse_cons, layout_snoc, instrLayout, append_assoc,
                  pre, scannedLayout] using step

/-- Resolve a site directly on the original program. The active ordinals are
innermost first, as recorded in an execution frame. -/
def siteAt (wire : Bytes) (ordinals : List Nat) (offset : Nat) : Option Nat := do
  let layout ← layoutRange offset ordinals.reverse wire.length 0 0 0 wire ⟨0, none⟩
  layout.index

theorem siteAt_correct (wire : Bytes) (code : List Instr) (h : Wire.scan wire = .program code)
    (ordinals : List Nat) (offset : Nat) :
    siteAt wire ordinals offset = (VM.ExecFrame.mk code wire.length ordinals).siteAt offset := by
  have walk := layoutRange_correct wire.length 0 0 0 offset ordinals.reverse wire [] ⟨0, none⟩
  rw [show scanRange wire.length 0 0 0 wire [] = .program code from h] at walk
  simp only [List.reverse_nil, codeLayout, append_empty, scannedLayout, Option.map_some,
    empty_append] at walk
  simp [siteAt, walk, ExecFrame.siteAt]

end RegScript.Walker
