import RegScript.NanoGatherScalar
import RegScript.NanoSegmentFee
import RegScript.NanoSegmentSource
import RegScript.NanoStackDepth
import RegScript.NanoAtomBytes

set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution TapeRefinement MeterViews WalkHashOps ControlBranch ReleaseMachine WalkSegments

private abbrev cs := RawSpend.cells
private abbrev machine (s : PresentedFrame.Shape) (extra : Nat) := MountedSeed.store s extra
private abbrev zeroId : Fin 64 := ⟨0,by decide⟩

def GatherBytes (i : Input s extra) (refs : Ordinals (M s extra)) (os : List Nat) (at_ : Nat) (xs : Bytes) : Prop :=
  ∀ f t,holds i refs os f t → ∀ k (ok : k<xs.length),octet f ((ports s extra).bytes (at_+k))=xs[k]

theorem GatherBytes.tail (all : GatherBytes i refs os at_ (x::xs)) : GatherBytes i refs os (at_+1) xs := by
  intro f t held k ok
  rw [show at_+1+k=at_+(k+1) by omega]
  exact all f t held (k+1) (by simp;omega)

private theorem bindLive {x : Option α} {y : Option β} {a : α → Option γ} {b : β → Option δ}
    (first : Option.Rel p x y) (next : ∀ u v,y=some v → p u v → Option.Rel q (a u) (b v)) : Option.Rel q (x.bind a) (y.bind b) := by
  cases first with | none => exact .none | some good => exact next _ _ rfl good

/-- Read the oldest selected bank element first, then delete that suffix. -/
def BulkSegments (i : Input s extra) (refs : Ordinals (M s extra)) (os : List Nat) (o pc len : Nat) : Prop :=
  let w := hashArea s extra
  let b := StoreFrame.bank zeroId cs
  let buf := (data w).inside buffer
  ∀ f st (v : Bank) (pre : Bytes) (count cap : Nat) (next : Nat → Plan (M s extra)),
    holds i refs os f st → Positioned (ports s extra) o pc len os f → Prefix w f pre →
    st.banks[0]?=some v → 0<count → count≤v.values.length → cap≤1024 → pre.length≤cap →
    let value := pre++(v.values.drop (v.values.length-count)).flatten
    let t := {st with banks:=st.banks.set 0 {v with values:=v.values.take (v.values.length-count)}}
    let body := takeRows (machine s extra) b buf cap
      (fun n => (Plan.action (trim (machine s extra) b v.values.length count)).seq (next n)) count pre.length
    if value.length≤cap then ∃ g,eval body f=eval (next value.length) g ∧ holds i refs os g t ∧
      Positioned (ports s extra) o pc len os g ∧ Prefix w g value ∧ HashRows w f g else eval body f=none

theorem gatherFold (i : Input s extra) (regions : BorrowedRegions i) (refs os) (o pc len : Nat) (cap : Nat)
    (limit : cap≤1024) (bulk : BulkSegments i refs os o pc len) (next : Next (M s extra))
    (finish_ : List Bytes → ReleaseMachine.State → Option α) (rel : Frame (M s extra) → α → Prop)
    (tags : Bytes) (at_ : Nat) (f : Frame (M s extra)) (st : ReleaseMachine.State) (ps : List Bytes)
    (wire : GatherBytes i refs os at_ tags) (code : st.code=tags) (count : ps.length≤64)
    (held : holds i refs os f st) (pos : Positioned (ports s extra) o pc len os f)
    (pre : Prefix (hashArea s extra) f ps.flatten) (room : ps.flatten.length≤cap)
    (done_ : ∀ g qs (t : ReleaseMachine.State),t.code=[] → holds i refs os g t → Positioned (ports s extra) o pc len os g →
      Prefix (hashArea s extra) g qs.flatten → HashRows (hashArea s extra) f g → qs.flatten.length≤cap → qs.length≤64 →
      Option.Rel rel (eval (next qs.flatten.length qs.length) g) (finish_ qs t)) :
    let w := hashArea s extra
    Option.Rel rel (eval (WalkSegments.gather (machine s extra) ((data w).inside temp) ((data w).inside buffer) (by decide)
      (ports s extra).bytes (fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0) cap next tags.length at_ ps.flatten.length ps.length) f)
      ((bounded os.head? cap tags.length ps st).bind fun q =>
        (ReleaseMachine.debit (VM.units q.1.length) q.2).bind fun paid => finish_ q.1 paid.2) := by
  intro w
  induction tags generalizing at_ f st ps with
  | nil =>
    have bound : VM.units ps.length<2^32 := by unfold VM.units;omega
    have source : bounded os.head? cap 0 ps st=some (ps,st) := by
      change (do let _ ← (guard (ps.flatten.length≤cap) : Option Unit);return (ps,st))=_
      rw [guard,if_pos room];rfl
    rw [show ([]:Bytes).length=0 from rfl,WalkSegments.gather,eval,source,Option.bind_some]
    apply bindLive (segmentFee i regions refs os f st held _ bound)
    rintro g ⟨_,paid⟩ got ⟨h,stable⟩
    have empty : paid.code=[] := by unfold debit at got;split at got <;> cases got;exact code
    have all := hashRetained s extra stable
    have keep {k : Nat} (a : Layout k Data) : ((data w).inside a).get g=((data w).inside a).get f :=
      congrArg (fun v => a.get ((Product.left Data WalkSha.width).get v)) all
    exact done_ g ps paid empty h (MeterViews.positioned stable pos) (keepPrefix pre (keep buffer)) ⟨keep node,keep indexRow⟩ room count
  | cons tag tags ih =>
    let start := {st with code:=tags}
    have startHeld := framedCode i refs os f st held tags
    have head : octet f ((ports s extra).bytes at_)=tag := by
      have atZero := wire f st held 0 (by simp)
      rw [Nat.add_zero] at atZero;exact atZero
    have fetched : codeByte st=some (tag,start) := by simp [codeByte,code,start]
    rw [List.length_cons,WalkSegments.gather,TapeInvocation.selectWord _ 255 tag.toNat _ f (congrArg UInt8.toNat head) (by have := tag.toNat_lt;omega),
      bounded_step,fetched,Option.bind_some,Option.bind_assoc]
    by_cases group : 128≤tag.toNat ∧ tag.toNat<192
    · rw [if_pos group,multi_eq os.head? ps tag start group,Option.bind_assoc]
      by_cases over : ps.length+(tag.toNat-127)>64
      · rw [if_pos over]
        cases start.banks[0]? <;>simp [show ¬ps.length+(tag.toNat-127)≤64 by omega,WalkValue.fail,eval] <;>exact .none
      rw [if_neg over,WalkStack.bankChoice _ _ _ f start startHeld.1.values]
      cases seen : start.banks[0]? with
      | none => exact .none
      | some v =>
        simp only [Option.bind_some]
        let n := tag.toNat-127
        by_cases fits : n≤v.values.length
        · have valid : n≤v.values.length ∧ ps.length+n≤64 := ⟨fits,by dsimp [n];omega⟩
          dsimp only [n] at fits valid
          simp only [if_pos fits,if_pos valid,Option.bind_some]
          let add := v.values.drop (v.values.length-n)
          let qs := ps++add
          let t : ReleaseMachine.State := {start with banks:=start.banks.set 0 {v with values:=v.values.take (v.values.length-n)}}
          have sizes : qs.length=ps.length+n := by simp [qs,add];omega
          have bytes_ : qs.flatten=ps.flatten++add.flatten := List.flatten_append ..
          have stage := bulk f start v ps.flatten n cap (fun used => WalkSegments.gather (machine s extra) ((data w).inside temp)
            ((data w).inside buffer) (by decide) (ports s extra).bytes (fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0)
            cap next tags.length (at_+1) used (ps.length+n)) startHeld pos pre seen (by dsimp [n];omega) fits limit room
          by_cases fitsBytes : qs.flatten.length≤cap
          · have ok : (ps.flatten++add.flatten).length≤cap := bytes_ ▸ fitsBytes
            rw [if_pos ok] at stage
            obtain ⟨g,mount,h,p,a,kept⟩ := stage
            rw [if_pos fitsBytes]
            rw [mount,←bytes_,←sizes]
            apply ih (at_+1) g t qs wire.tail rfl (by omega) h p (bytes_ ▸ a) fitsBytes
            intro z vs u empty rep here assembled cells bound sizes_
            exact done_ z vs u empty rep here assembled (kept.trans cells) bound sizes_
          · rw [if_neg (show ¬(ps.flatten++add.flatten).length≤cap from bytes_ ▸ fitsBytes)] at stage
            rw [stage,if_neg fitsBytes];exact .none
        · dsimp only [n] at fits
          simp only [fits,false_and,if_false,Option.bind_none];exact .none
    · rw [if_neg group,single_eq os.head? ps tag start group]
      by_cases before : ps.length<64
      · simp only [if_pos before,Option.bind_map,Function.comp_def]
        let tailPlan := fun used => WalkSegments.gather (machine s extra) ((data w).inside temp) ((data w).inside buffer)
          (by decide) (ports s extra).bytes (fun n => PresentedWalk.cost s 64 cs (workspace extra) n 0) cap next tags.length (at_+1) used (ps.length+1)
        let finish := fun (x : Bytes) (t : ReleaseMachine.State) => (bounded os.head? cap tags.length (ps++[x]) t).bind fun q =>
          (debit (VM.units q.1.length) q.2).bind fun paid => finish_ q.1 paid.2
        have norm (q : Bytes × ReleaseMachine.State) : ((if (ps++[q.1]).flatten.length≤cap then bounded os.head? cap tags.length (ps++[q.1]) q.2 else none).bind
            (fun z => (debit (VM.units z.1.length) z.2).bind fun paid => finish_ z.1 paid.2))=
            if ps.flatten.length+q.1.length≤cap then finish q.1 q.2 else none := by
          have same : (ps++[q.1]).flatten.length=ps.flatten.length+q.1.length := by simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append]
          rw [same];split <;>rfl
        simp only [norm]
        apply gatherScalar i regions refs os o pc len f start startHeld pos ps.flatten tag cap limit pre tailPlan finish rel
        intro g x t selected live here assembled saved space
        have fields := (sourceResult start startHeld.1.fits os.head? tag x t selected).2
        have after : t.code=tags := congrArg ReleaseMachine.State.code fields
        have size : (ps++[x]).length≤64 := by simp;omega
        have bytes_ : (ps++[x]).flatten=ps.flatten++x := by simp
        have loop := ih (at_+1) g t (ps++[x]) wire.tail after size live here (bytes_ ▸ assembled) (by simpa only [bytes_,List.length_append] using space)
        simp only [bytes_,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at loop
        apply loop
        intro z vs u empty rep place out cells bound count_
        exact done_ z vs u empty rep place out (saved.trans cells) bound count_
      · rw [if_neg before,if_neg before];exact .none

end RegScript.NanoBase.MountedTrace
