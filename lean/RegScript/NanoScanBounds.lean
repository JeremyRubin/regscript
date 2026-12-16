import RegScript.NanoDirectoryPosition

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
    (h : lengths Header.readU32 n w=some (xs,rest)) : xs.length=n ∧ ∀ x∈xs,0<x := by
  induction n generalizing w xs rest with
  | zero => cases h; simp
  | succ n ih =>
    simp only [lengths,bind,Option.bind_eq_some_iff] at h
    obtain ⟨⟨x,y⟩,_,_,nonzero,⟨tail,r⟩,read,e⟩ := h
    cases e
    have nz : 0<x := by unfold guard at nonzero;split at nonzero <;> first | assumption | contradiction
    obtain ⟨count,all⟩ := ih _ _ _ read
    simp [count,nz];exact all

private theorem spans (limit pc : Nat) (sizes : List Nat) (rs : List Span) (main : Span)
    (room : pc≤limit) (positive : ∀ z∈sizes,0<z) (h : split limit pc sizes=some (rs,main)) :
    rs.length=sizes.length ∧ rs.length≤limit-pc ∧ ∀ span∈main::rs,span.start+span.size≤limit := by
  induction sizes generalizing pc rs main with
  | nil => cases h; simp;omega
  | cons x xs ih =>
    simp only [split,bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ok,⟨ss,m⟩,rec,eq⟩ := h
    cases eq
    have cap : pc+x≤limit := by unfold guard at ok; split at ok <;> first | assumption | contradiction
    obtain ⟨count,fit,each⟩ := ih _ _ _ cap (fun _ h => positive _ (List.mem_cons_of_mem _ h)) rec
    have nz := positive x (by simp)
    simp only [List.length_cons,count,List.mem_cons,forall_eq_or_imp] at *
    exact ⟨True.intro,by omega,each.1,cap,each.2⟩

structure Fits (p : Plan) (len : Nat) : Prop where
  banks : p.banks.length≤64
  routines : p.routines.length≤min len 255
  spans : ∀ x∈p.main::p.routines,x.start+x.size≤len

/-- Every active descriptor fits the live prefix and the number of
routines fits both the 255-row table and the byte-bounded dispatch. -/
theorem directory (w : Wire) (p : Plan) (cost : Nat) (h : DirectoryPosition.parse w=some (p,cost)) : Fits p w.length := by
  rw [DirectoryPosition.parse_eq] at h
  simp only [DirectorySpans.parse,bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨hdr,tail⟩,header,⟨bs,used,data⟩,banks,⟨n,ds⟩,_,_,range,⟨ns,code⟩,sz,⟨rs,m⟩,spl,eq⟩ := h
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
  obtain ⟨count,positive⟩ := lengths_fit _ _ _ _ sz
  obtain ⟨equal,len,fit⟩ := spans _ _ _ _ _ (Nat.sub_le ..) positive spl
  dsimp only at bankLen
  exact ⟨by dsimp only;omega,by dsimp only;omega,fit⟩

end RegScript.NanoBase.ScanBounds
