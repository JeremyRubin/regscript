import RegScript.Nano.Directory.Bounds

namespace RegScript.NanoBase.ScanBounds
open ReleaseDirectory DirectorySpans

private theorem bankCount (n used : Nat) (wire : Wire) (bs : List Bank) (endPos : Nat) (rest : Wire)
    (h : bankTable Header.readU32 place n used wire=some (bs,endPos,rest)) : bs.length=n := by
  induction n generalizing used wire bs endPos rest with
  | zero => cases h; rfl
  | succ n ih =>
    simp only [bankTable,bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨_,_⟩,_,⟨_,_⟩,_,_,_,⟨tail,a,r⟩,rec,e⟩ := h
    cases e; simp [ih _ _ tail a r rec]

private theorem lengths_fit (n : Nat) (w : Wire) (xs : List Nat) (rest : Wire)
    (h : lengths Header.readU32 n w=some (xs,rest)) : xs.length=n := by
  induction n generalizing w xs rest with
  | zero => cases h; rfl
  | succ n ih =>
    simp only [lengths,bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨_,_⟩,_,⟨tail,r⟩,read,e⟩ := h
    cases e; simp [ih _ _ _ read]

private theorem spans (limit pc : Nat) (sizes : List Nat) (rs : List Span) (main : Span)
    (prev : Option Span) (room : pc≤limit) (valid : ∀ s∈prev,s.start+s.size≤limit)
    (h : split limit pc sizes prev=some (rs,main)) :
    rs.length=sizes.length ∧ ∀ span∈main::rs,span.start+span.size≤limit := by
  induction sizes generalizing pc rs main prev with
  | nil => cases h; simp;omega
  | cons x xs ih =>
    simp only [split,bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ok,span,chosen,⟨ss,m⟩,rec,eq⟩ := h
    cases eq
    have cap : pc+x≤limit := by unfold guard at ok; split at ok <;> first | assumption | contradiction
    have good : span.start+span.size≤limit := by
      unfold inheritBody at chosen
      split at chosen
      · exact valid _ chosen
      · cases chosen; exact cap
    obtain ⟨count,each⟩ := ih _ _ _ _ cap (by simpa using good) rec
    simp only [List.length_cons,count,List.mem_cons,forall_eq_or_imp] at *
    exact ⟨True.intro,each.1,good,each.2⟩

structure Fits (p : Plan) (len : Nat) : Prop where
  banks : p.banks.length≤64
  routines : p.routines.length≤min len 255
  spans : ∀ x∈p.main::p.routines,x.start+x.size≤len

/-- Every active descriptor fits the live prefix and the number of
routines fits both the 255-row table and the byte-bounded dispatch. -/
theorem directory (w : Wire) (p : Plan) (cost : Nat) (h : DirectoryPosition.parse w=some (p,cost)) : Fits p w.length := by
  rw [DirectoryPosition.parse_eq] at h
  simp only [DirectorySpans.parse,bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨hdr,tail⟩,header,⟨bs,used,data⟩,banks,⟨n,ds⟩,read,_,range,⟨ns,code⟩,sz,⟨rs,m⟩,spl,eq⟩ := h
  cases eq
  have bankLen := bankCount _ _ _ _ _ _ banks
  have headerCap : hdr.banks≤64 := by
    cases w with
    | nil => contradiction
    | cons b bs =>
      simp only [Compute.readHeader] at header
      split at header
      · contradiction
      · split at header
        · split at header <;> cases header;dsimp only;omega
        · simp only [bind,Option.bind_eq_some_iff] at header
          obtain ⟨⟨_,_⟩,_,last⟩ := header
          split at last <;> cases last;dsimp only;omega
  have rn : n≤255 := by unfold guard at range;split at range <;> first | assumption | contradiction
  have count := lengths_fit _ _ _ _ sz
  have first : tail <:+ w := (SizedHeader.tail_eq w hdr tail header).1 ▸ List.drop_suffix ..
  have suffix := ((u32_suffix read).trans ((banks_suffix _ _ _ _ _ _ banks).trans first)).length_le
  have cursor := DirectoryPosition.sizes_eq ds n 0
  rw [List.drop_zero,sz] at cursor
  obtain ⟨⟨_,next⟩,sizes,_⟩ := Option.map_eq_some_iff.mp cursor
  have space := DirectoryPosition.sizes_space _ _ _ _ _ sizes
  have end_ := DirectoryPosition.sizes_bound _ _ _ _ _ sizes (Nat.zero_le _)
  obtain ⟨equal,fit⟩ := spans _ _ _ _ _ none (Nat.sub_le ..) (by simp) spl
  dsimp only at bankLen equal suffix space
  exact ⟨by dsimp only;omega,by dsimp only;omega,fit⟩

end RegScript.NanoBase.ScanBounds
