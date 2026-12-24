import RegScript.Nano.Batch.Records

namespace RegScript.NanoBase.WalkBatch
open ReleaseBatch ControlBranch TapeInvocation

private theorem pairMap {r : α → β → Prop} {x : Option α} {y : Option β}
    {u : α → α} {v : β → β} (ok : Option.Rel r x y)
    (step : ∀ a b,r a b → r (u a) (v b)) : Option.Rel r (x.map u) (y.map v) := by
  cases ok with
  | none => exact .none
  | some h => exact .some (step _ _ h)

/-- The restore postcondition uses the frame before loading arguments.
Register masks are indexed by the called ID, even for aliases. -/
theorem Runtime.direct {p : Ports n m bs cs} {fee : Fee m} {call : Invoke m}
    {rel : Frame m → σ → Prop} {d : ReleaseControl.Directory} {code : Bytes}
    (e : ReleaseControl.Effects σ) (invoke : ReleaseControl.Invoke σ) (os : List Nat) (ifs : Nat)
    (model : Runtime p fee call (ReleaseControl.callEffects e invoke os ifs) rel d code)
    (f : Frame m) (st : σ) (held : rel f st) (pc width : Nat) (wire rest : Bytes)
    (dir : ReleaseControl.Direct) (h : UInt8) (head : h=92 ∨ h=94) (seg : Section code (pc+1) wire)
    (parsed : record (ReleaseControl.arities d) d.cursorBanks.length wire = some (dir.target,rest))
    (banks : dir.banks=d.cursorBanks) (policy : dir.restore=(if h=94 then d.returns[dir.target.id]? else none))
    (room : width=1+wire.length-rest.length)
    (saved : ∀ j : Fin 255, ∀ v,d.returns[j.val]?=some v → ∀ g t,rel g t →
      rel (copied (reg p) (f ∘ mask p j) f g (List.finRange _)) (e.restore v st t)) :
    Option.Rel rel (eval (plan p fee h pc width call) f) (ReleaseControl.runDirect e invoke os ifs st dir) := by
  cases wire with
  | nil => contradiction
  | cons id wire =>
    obtain ⟨small,key,valid,a,cap,arity,arg⟩ := model.recordInfo f st held _ _ _ _ parsed
    have size := (args_suffix _ _ _ _ _ arg).length_le
    have header : readWord f (getByte p (pc+1))=id.toNat :=
      congrArg UInt8.toNat (Section.pins p f code (id::wire) (pc+1) seg (model.encoded f st held) 0 (by simp))
    simp only [List.length_cons] at room
    have noBatch : h≠93 := by rcases head with rfl|rfl <;> decide
    let index := (⟨id.toNat,small⟩ : Fin 255)
    let work := Plan.word (p.arity index) 15 fun count =>
      WalkBatch.arguments p fee (pc+width) (fun after => if after=pc+width then call id.toNat else stop)
        count 0 (pc+1+1)
    let ce := ReleaseControl.callEffects e invoke os ifs
    let result := (loadArgs ce d.cursorBanks dir.target.arguments 0 st).bind (invoke os ifs id.toNat)
    have good : Option.Rel rel (eval work f) result := by
      unfold work; rw [selectWord _ _ _ _ _ arity cap]
      apply model.arguments f st held 0 a (pc+1+1) (pc+width) wire rest dir.target.arguments
        seg.tail arg (by omega) (by omega) (by omega)
      intro g t hg
      rw [if_pos (by omega)]
      exact model.invoke _ _ _ hg valid
    rw [plan,if_neg noBatch,WalkBatch.direct,selectWord _ _ _ _ _ header (by omega),dif_pos small]
    have resultEq : ReleaseControl.runDirect e invoke os ifs st dir =
        result.map (fun t => match dir.restore with | none => t | some v => e.restore v st t) := by
      simp only [ReleaseControl.runDirect,bind,banks,key,result,ce]
      cases loadArgs (ReleaseControl.callEffects e invoke os ifs) d.cursorBanks dir.target.arguments 0 st with
      | none => rfl
      | some t =>
        simp only [Option.bind_some]
        cases invoke os ifs id.toNat t <;> rfl
    rw [resultEq,policy,key]
    change Option.Rel rel (eval (if h==94 then restore (reg p) (mask p index) work else work) f) _
    rcases head with rfl|rfl
    · simp only [show (92:UInt8)≠94 by decide,if_false,beq_iff_eq]
      simpa using good
    · have length := model.valid.returns
      have live : id.toNat<d.returns.length := by omega
      simp only [beq_self_eq_true,if_true,List.getElem?_eq_getElem live,restore_eq]
      exact pairMap good (saved index _ (List.getElem?_eq_getElem live))

end RegScript.NanoBase.WalkBatch
