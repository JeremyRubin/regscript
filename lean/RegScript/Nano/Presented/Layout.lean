import RegScript.Nano.Presented.Header
import RegScript.Nano.Directory.Refinement

namespace RegScript.NanoBase.PresentedDirectory
open DirectoryMachine CandidateProbe

set_option maxRecDepth 4096 in
/-- Authentication chooses the live program and its canonical header.
Directory parsing receives exactly those bytes, count and cursor. -/
theorem input_layout (script stream item control : List UInt8) (annex : Option (List UInt8))
    (scratch : Frame (DirectoryMachine.size (capacity (PresentedFrame.shape script stream item control annex)))) :
    let s := PresentedFrame.shape script stream item control annex
    let input := PresentedFrame.input script stream item control annex
    Option.Rel (fun out (p : ReleaseHost.Envelope × DirectorySpans.Plan × Nat) =>
      PresentedFrame.observe s ((source s).get out)=some p.1 ∧
      Reports (p.1.program.map UInt8.toFin) p.2.1.header (state (capacity s) ((directory s).get out)) p.2)
      (run (body s) (Product.pack input scratch))
      (do let e ← PresentedFrame.frame script stream item control annex
          let (plan,k) ← DirectoryPosition.parse (e.program.map UInt8.toFin)
          return (e,plan,k)) := by
  let s := PresentedFrame.shape script stream item control annex
  let input : Frame (PresentedFrame.size s) := PresentedFrame.input script stream item control annex
  dsimp only
  erw [PresentedDirectory.body_eq s input scratch,PresentedFrame.frame]
  cases ran : run (PresentedFrame.body s) input with
  | none => exact .none
  | some a =>
    change Option.Rel _ (if a (PresentedFrame.headerPin s 36) then _ else none) ((PresentedFrame.observe s a).bind _)
    have valid := PresentedFrame.header_valid s a
    cases view : PresentedFrame.observe s a with
    | none => rw [view] at valid; rw [←valid]; exact .none
    | some e =>
      rw [view] at valid
      rw [←valid]
      have ok : PresentedFrame.frame script stream item control annex=some e := by
        change (run (PresentedFrame.body s) input).bind _ = _; rw [ran]; exact view
      have fit := capacity_eq _ _ _ _ _ e ok
      obtain ⟨h,rest,read,metadata⟩ := PresentedFrame.header_source _ _ _ _ _ a e ran view
      obtain ⟨count,routineCount,pos⟩ := start_eq s a scratch h _ metadata
      obtain ⟨banks_,offset⟩ := PresentedFrame.header_bounds _ _ _ read
      obtain ⟨live_,bytes_⟩ := live_program s a scratch e view fit
      let st := state (capacity s) (seeded s a scratch)
      have data : wire st=e.program.map UInt8.toFin := by
        change (st.bytes.toList.take _).map _=_
        rw [show (st.word live).toNat=e.program.length from live_,bytes_]
      have occupied : val st live ≤ capacity s := by rw [show val st live=e.program.length from live_]; exact fit
      have start : val st position=(e.program.map UInt8.toFin).length-rest.length := pos.trans offset
      have source := body_release (seeded s a scratch) h occupied count routineCount (Compute.header_valid read).2.1 banks_ (by
        change val st position≤(wire st).length; rw [data,start]; exact Nat.sub_le ..)
      change Option.Rel _ _ (DirectoryPosition.after (wire st) h (val st position)) at source
      rw [data,start] at source
      change Option.Rel _ ((run (DirectoryMachine.body (capacity s)) (seeded s a scratch)).map (Product.pack a))
        ((DirectoryPosition.parse (e.program.map UInt8.toFin)).bind _)
      rw [DirectoryPosition.parse,read]
      simp only [bind,Option.bind_some]
      cases left : run (DirectoryMachine.body (capacity s)) (seeded s a scratch) <;>
        cases right : DirectoryPosition.after (e.program.map UInt8.toFin) h ((e.program.map UInt8.toFin).length-rest.length) <;>
        rw [left,right] at source
      · exact .none
      · cases source
      · cases source
      · rename_i g p
        obtain ⟨d,k⟩ := p
        have fields := Option.rel_some_some.mp source
        refine .some ⟨?_,?_⟩
        · change PresentedFrame.observe s ((Product.left _ _).get (Product.pack _ _))=_
          rw [Product.left_get]; exact view
        · change Reports (e.program.map UInt8.toFin) d.header (state (capacity s) ((Product.right (PresentedFrame.size s) (DirectoryMachine.size (capacity s))).get (Product.pack a g))) (d,k)
          rw [Product.right_get,fields.header]; exact fields

end RegScript.NanoBase.PresentedDirectory
