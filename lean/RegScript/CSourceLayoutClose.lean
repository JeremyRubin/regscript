import RegScript.CSourceLayoutHeader

namespace RegScript.CSource.LayoutPass
open Driver Step Native Native.Execute

/-- Only loops containing the actual target are allowed to borrow an
ordinal byte. Outside that interval the fourth array is never read. -/
def OrdinalsOK (wire : Bytes) (target : UInt32) (ord : Fin 4 → Option UInt8) (value : Nat → UInt8) :=
  ∀ j : Fin 4, ∀ lo hi, AtDepth wire (j.val + 1) lo hi →
    lo ≤ target.toNat ∧ target.toNat < hi → ord j = some (value j.val)

private theorem reader_end {wire : Bytes} {c u : Step.State μ} {s t : Scan.State}
    (reader : ScanStack.Rep c s) (atEnd : c.pos = c.limit) (bound : Scan.loops s.frames ≤ 4)
    (more : Scan.step wire s = .inr t)
    (plain : Step.call ⟨true,false⟩ (withSourceRepeat (header wire)) c = some (.more,u)) :
    ScanStack.Rep u t := by
  have base := ScanStack.step_end wire (header wire) reader atEnd bound
  rw [more] at base
  obtain ⟨other, eq, rep, _⟩ := base
  rw [plain] at eq
  cases eq
  exact rep

private theorem update_reader {s : Step.State μ} {t : Scan.State} (rep : ScanStack.Rep s t)
    (l : Step.Layout) : ScanStack.Rep {s with layout := l} t :=
  ⟨rep.pos,rep.limit,rep.depth,rep.loops,rep.slots⟩

private theorem top_frame {c : Step.State μ} {s : Scan.State} {f fs}
    (rep : ScanStack.Rep c s) (stack : s.frames = f :: fs) :
    ∃ i : Fin 36, ∃ word : ScanStack.Frame,
      i.val = fs.length ∧ c.slots.frames i = some word ∧
      word.visits = (if f.loop then 1 else 0) ∧ word.resume.toNat = f.resume ∧
      word.parentEnd.toNat = f.parentEnd ∧ c.depth ≠ 0 ∧ wordIndex 36 (c.depth - 1) = some i := by
  have slots := rep.slots
  have depth := rep.depth
  rw [stack] at slots depth
  cases slots with
  | cons i idx word read visits resume parent tail =>
    have dt : c.depth.toNat = i.val + 1 := by simpa [idx] using depth
    exact ⟨i,word,idx,read,visits,resume,parent,fun e => by simp [e] at dt, ScanStack.prior_index i dt⟩

local instance : NatCast UInt64 := ⟨UInt64.ofNat⟩

theorem step_end {wire : Bytes} {target : UInt32} {ord : Fin 4 → Option UInt8}
    {c : Step.State μ} {s t : Scan.State} {log : Layout.Log UInt64}
    (rep : Rep wire target ord c s log) (safe : Scan.Valid wire.length s)
    (atEnd : c.pos = c.limit) (more : Scan.step wire s = .inr t)
    (value : Nat → UInt8) (known : OrdinalsOK wire target ord value) :
    ∃ out, step wire c = some (.more,out) ∧ out.payload = c.payload ∧
      Rep wire target ord out t (Layout.observe wire target.toNat (fun i => (value i).toNat) s log) := by
  obtain ⟨pc,hi,fs⟩ := s
  obtain ⟨counts,rs⟩ := log
  obtain ⟨reader,offset,ordinals,next,result,stack,scopes⟩ := rep
  have pointed := scopes.next target.toNat (fun i => (value i).toNat) more
  have endEq : pc = hi := reader.pos.symm.trans ((congrArg UInt64.toNat atEnd).trans reader.limit)
  have run := more
  rw [Scan.step, if_pos endEq] at more
  unfold Layout.observe at pointed ⊢
  simp only [endEq] at pointed ⊢
  dsimp only at stack more reader scopes
  cases stack with
  | nil => contradiction
  | @branch stop parent fs rs tail =>
    obtain ⟨i,f,idx,slot,visits,resume,_,nonzero,top⟩ := top_frame reader rfl
    have branch : f.visits = 0 := visits
    have calls (layout : Bool) := Step.call_if ⟨true,layout⟩ (withSourceRepeat (header wire)) c i f
      atEnd nonzero top slot branch
    by_cases rest : hi < stop
    · have physical : c.pos < f.resume.toUInt64 := by
        simpa [UInt64.lt_iff_toNat_lt, reader.pos,endEq,resume] using rest
      simp only [physical, decide_true, Bool.and_self, if_true] at calls
      simp [rest, endEq] at more
      cases more
      have r := reader_end reader atEnd safe.2.2.2 run (calls false)
      cases rs <;> refine ⟨_,calls true,rfl,r,offset,ordinals,next,result,.branch tail,pointed⟩
    · have physical : ¬ c.pos < f.resume.toUInt64 := by
        simpa [UInt64.lt_iff_toNat_lt, reader.pos,endEq,resume] using rest
      simp only [physical, decide_false, Bool.and_false, Bool.false_eq_true, if_false] at calls
      simp [rest,endEq] at more
      cases more
      have r := reader_end reader atEnd safe.2.2.2 run (calls false)
      cases rs <;> refine ⟨_,calls true,rfl,r,offset,ordinals,next,result,tail,pointed⟩
  | @loop stop parent fs rs r i j idx index word slot len start n count copies bounded tail =>
    obtain ⟨k,f,kIdx,read,visits,resume,saved,nz,top⟩ := top_frame reader rfl
    have indices : k = i := Fin.ext (kIdx.trans idx.symm)
    subst k
    rw [slot] at read
    cases read
    change word.resume.toNat = stop at resume
    have last : word.visits = 1 := visits
    have d := reader.loops
    have lc : c.loops.toNat = j.val + 1 := by
      simpa [Scan.loops,index] using d
    have loopSlot := ScanStack.prior_index j lc
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false, Sum.inr.injEq] at more
    cases more
    let base := {counted c i word with
      loops := c.loops - 1
      depth := c.depth - 1
      pos := word.resume.toUInt64
      limit := word.parentEnd.toUInt64}
    have plain : Step.call ⟨true,false⟩ (withSourceRepeat (header wire)) c = some (.more,base) :=
      (Step.scan_repeat_pop wire fs (header wire) c i j word atEnd nz top loopSlot slot last).1
    have rBase := reader_end reader atEnd safe.2.2.2 run plain
    have body : AtDepth wire (j.val + 1) (stop - r.length) stop := by
      have ss := scopes.saved
      change Layout.SavedScopes wire hi (⟨true,stop,parent⟩ :: fs) (r :: rs) at ss
      cases ss with
      | loop logged inner _ _ => simpa [index] using inner
    have lo : (word.resume - word.len.toUInt32).toNat = stop - r.length := by
      rw [UInt32.toNat_sub_of_le _ _ bounded, UInt8.toNat_toUInt32, resume, len]
    have get : word.resume - word.len.toUInt32 ≤ c.layout.offset ∧ c.layout.offset < word.resume →
        c.layout.ordinal j = some (value j.val) := by
      intro hit
      rw [ordinals]
      apply known j _ _ body
      rw [← lo, ← resume, ← offset]
      exact ⟨UInt32.le_iff_toNat_le.mp hit.1, UInt32.lt_iff_toNat_lt.mp hit.2⟩
    have afterSlot : (counted c i word).slots.frames i = some {word with visits := word.visits - 1} := by
      change (if i = i then some _ else _) = some _
      rw [if_pos rfl]
    have call := Step.call_repeat_layout ⟨true,true⟩ (withSourceRepeat (header wire)) c (counted c i word)
      i j j word {word with visits := word.visits - 1} atEnd nz top loopSlot slot (by simp [last]) rfl
      (sourceNext_last c i j word slot last) afterSlot loopSlot r.base n (value j.val) start count get
    change step wire c = _ at call
    let observed := Layout.closeRepeat target.toNat (stop - r.length) stop r.base r.copies
      (value (Scan.loops fs)).toNat counts
    let physical := Layout.closeRepeat c.layout.offset.toNat (word.resume - word.len.toUInt32).toNat
        word.resume.toNat r.base (n.toNat + 1) (value j.val).toNat (⟨c.layout.next,c.layout.result⟩ : Layout.Counters UInt64)
    have counters : physical = observed := by
      simp only [physical,observed,offset,lo,resume,copies,index,next,result]
    let layout := {c.layout with next := observed.next, result := observed.selected}
    change step wire c = some (.more, {base with layout := {c.layout with next := physical.next, result := physical.selected}}) at call
    rw [counters] at call
    refine ⟨{base with layout},call,rfl,update_reader rBase _,offset,ordinals,rfl,rfl,?_,pointed⟩
    apply tail.transport
    · intro k hk
      have ne : k ≠ i := fun e => by subst k; omega
      change (if k = i then _ else _) = _
      rw [if_neg ne]
    · intros; rfl
    · intros; rfl

end RegScript.CSource.LayoutPass
