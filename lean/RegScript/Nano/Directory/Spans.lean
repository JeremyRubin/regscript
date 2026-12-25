import RegScript.Nano.Admission.HeaderSize
import RegScript.ReleaseDirectory

namespace RegScript.NanoBase.DirectorySpans
open ReleaseDirectory

/-- Absolute byte positions into the authenticated program buffer. -/
structure Span where
  start : Nat
  size : Nat
deriving DecidableEq, Repr

def Span.bytes (s : Span) (wire : Wire) := ReleaseDirectory.bytes ((wire.drop s.start).take s.size)

structure Plan where
  header : Compute.Header
  banks : List Bank
  bankBytes : Nat
  routines : List Span
  main : Span
  descriptors : List Descriptor
deriving DecidableEq, Repr

def Plan.materialize (p : Plan) (wire : Wire) : ReleaseDirectory.Directory :=
  ⟨p.header,p.banks,p.bankBytes,p.routines.map (·.bytes wire),p.main.bytes wire,(p.main.start,p.routines.map Span.start),
    p.descriptors.map Descriptor.arity,p.descriptors.map Descriptor.returns⟩

/-- Positive lengths advance the physical cursor. An alias reuses the last
resolved span; the suffix after the physical bodies belongs to main. -/
def split (limit start : Nat) (sizes : List Nat) (prev : Option Span := none) : Option (List Span × Span) :=
  match sizes with
  | [] => some ([],⟨start,limit-start⟩)
  | n::ns => do
    guard (start+n≤limit)
    let span ← inheritBody n prev ⟨start,n⟩
    let (r,m) ← split limit (start+n) ns (some span)
    return (span::r,m)

theorem split_positions {limit pc : Nat} {ns : List Nat} {prev : Option Span}
    {rs : List Span} {main : Span} (ok : split limit pc ns prev = some (rs,main)) :
    positions pc ns ((prev.map Span.start).getD 0) = (main.start,rs.map Span.start) := by
  induction ns generalizing pc prev rs with
  | nil => cases ok; rfl
  | cons n ns ih =>
    simp only [split,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,span,chosen,⟨rest,m⟩,rec,done⟩ := ok
    cases done
    have start : (if n = 0 then (prev.map Span.start).getD 0 else pc) = span.start := by
      by_cases zero : n = 0
      · simp [inheritBody,zero] at chosen
        simp [zero,chosen]
      · simp [inheritBody,zero] at chosen
        simp [zero,←chosen]
    have tail := ih rec
    change positions (pc+n) ns span.start = _ at tail
    rw [positions,start,tail]
    rfl

theorem split_eq (wire : Wire) (ns : List Nat) (start : Nat) (fits : start ≤ wire.length)
    (prev : Option Span := none) :
    (split wire.length start ns prev).map (fun (r,m) => (r.map (·.bytes wire),m.bytes wire)) =
      splitBodies ns (wire.drop start) (prev.map (·.bytes wire)) := by
  induction ns generalizing start prev with
  | nil =>
    change some ([],ReleaseDirectory.bytes ((wire.drop start).take (wire.length-start))) = _
    rw [←List.length_drop,List.take_length]; rfl
  | cons n ns ih =>
    by_cases ok : start+n≤wire.length
    · have room : n ≤ (wire.drop start).length := by simp; omega
      simp only [split,splitBodies,ok,room,guard,if_true,bind,List.drop_drop]
      have select : inheritBody n (prev.map (·.bytes wire)) (bytes ((wire.drop start).take n)) =
          (inheritBody n prev ⟨start,n⟩).map (·.bytes wire) := by
        by_cases z : n=0 <;> simp [inheritBody,z,Span.bytes]
      rw [select]
      cases choose : inheritBody n prev ⟨start,n⟩ with
      | none => rfl
      | some span =>
        have ref := ih (start+n) ok (some span)
        simp only [Option.map_some] at ref
        cases hr : split wire.length (start+n) ns (some span) with
        | none => rw [hr] at ref; simp [←ref,hr]
        | some p =>
          obtain ⟨r,m⟩ := p
          rw [hr,Option.map_some] at ref
          simp [←ref,hr]
    · have room : ¬n ≤ (wire.drop start).length := by simp; omega
      simp only [split,splitBodies,ok,room,guard,if_false,failure,bind,Option.bind_none,Option.map_none]

theorem u32_suffix {wire rest : Wire} {n : Nat} (ok : Header.readU32 wire = some (n,rest)) : rest <:+ wire := by
  unfold Header.readU32 at ok
  cases h : Compute.readUleb 5 wire with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨n',r⟩ := p
    by_cases good : n'<2^32
    · simp [h,Option.filter_some,good] at ok
      obtain ⟨_,rfl⟩ := ok
      exact ⟨Compute.uleb n',(Compute.read_canonical h).symm⟩
    · simp [h,Option.filter_some,good] at ok

theorem banks_suffix (count used : Nat) (wire : Wire) (bs : List Bank) (arena : Nat) (endWire : Wire)
    (ok : bankTable Header.readU32 ReleaseDirectory.place count used wire = some (bs,arena,endWire)) :
    endWire <:+ wire := by
  induction count generalizing used wire bs arena endWire with
  | zero => cases ok; simp
  | succ count ih =>
    simp only [bankTable,bind] at ok
    rcases Option.bind_eq_some_iff.mp ok with ⟨⟨a,x⟩,r1,r2⟩
    rcases Option.bind_eq_some_iff.mp r2 with ⟨⟨b,y⟩,capRead,r3⟩
    rcases Option.bind_eq_some_iff.mp r3 with ⟨slot,_,r4⟩
    rcases Option.bind_eq_some_iff.mp r4 with ⟨⟨tail,last,rem⟩,recRead,final⟩
    cases final
    exact (ih _ _ _ _ _ recRead).trans ((u32_suffix capRead).trans (u32_suffix r1))

/-- Decode the optional bytes following an already framed descriptor word. -/
def extension (field : Nat) (bytes : Wire) : Option (Descriptor × Wire) :=
  descriptor (fun input => some (field,input)) octet bytes

theorem descriptor_eq (wire : Wire) :
    descriptor Header.readU32 octet wire =
      (Header.readU32 wire).bind fun (field,tail) => extension field tail := by
  unfold extension descriptor
  cases Header.readU32 wire with
  | none => rfl
  | some p => obtain ⟨n,bs⟩ := p; rfl

theorem extension_suffix {wire rest : Wire} {n : Nat} {d : Descriptor}
    (ok : extension n wire = some (d,rest)) : rest <:+ wire := by
  simp only [extension,descriptor,bind,Option.bind_some] at ok
  split at ok
  · cases ok; exact List.suffix_refl _
  cases wire with
  | nil => contradiction
  | cons b bs =>
    simp only [octet,Option.bind_some,Option.bind_eq_some_iff] at ok
    obtain ⟨_,_,ok⟩ := ok
    split at ok
    · cases ok; exact List.suffix_cons ..
    cases bs with
    | nil => contradiction
    | cons lo bs =>
      cases bs with
      | nil => contradiction
      | cons hi tail =>
        simp only [Option.bind_some,Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,last⟩ := ok
        cases last
        exact (List.suffix_cons ..).trans ((List.suffix_cons ..).trans (List.suffix_cons ..))

private theorem sizes_suffix (count : Nat) (wire : Wire) (sizes : List Descriptor) (rem : Wire)
    (ok : lengths (descriptor Header.readU32 octet) count wire = some (sizes,rem)) : rem <:+ wire := by
  induction count generalizing wire sizes rem with
  | zero => cases ok; simp
  | succ count ih =>
    simp only [lengths,bind] at ok
    rcases Option.bind_eq_some_iff.mp ok with ⟨⟨size,rest⟩,read,tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨⟨ns,code⟩,recRead,fin⟩
    cases fin
    rw [descriptor_eq] at read
    obtain ⟨⟨n,mid⟩,word,ext⟩ := Option.bind_eq_some_iff.mp read
    exact (ih _ _ _ recRead).trans ((extension_suffix ext).trans (u32_suffix word))

def parse (wire : Wire) : Option (Plan × Nat) := do
  let (hdr,rest) ← Compute.readHeader wire
  let (banks,used,data) ← bankTable Header.readU32 ReleaseDirectory.place hdr.banks 0 rest
  guard ((banks.map Bank.cursorCount).sum ≤ 255)
  let (entries,code) ← lengths (descriptor Header.readU32 octet) hdr.routines data
  let (spans,main) ← split wire.length (wire.length-code.length) (entries.map Descriptor.size)
  return (⟨hdr,banks,used,spans,main,entries⟩,hdr.banks+hdr.routines)

theorem parse_eq (wire : Wire) :
    (parse wire).map (fun (p,cost) => (p.materialize wire,cost)) = ReleaseDirectory.layout wire := by
  unfold parse ReleaseDirectory.layout
  cases hdr : Compute.readHeader wire with
  | none => rfl
  | some h =>
    obtain ⟨h,rest⟩ := h
    have first : rest <:+ wire := (SizedHeader.tail_eq wire h rest hdr).1 ▸ List.drop_suffix ..
    simp only [bind,Option.bind_some]
    cases slots : bankTable Header.readU32 ReleaseDirectory.place h.banks 0 rest with
    | none => rfl
    | some b =>
      obtain ⟨bs,used,data⟩ := b
      have second := (banks_suffix _ _ _ _ _ _ slots).trans first
      simp only [Option.bind_some]
      by_cases enough : (bs.map Bank.cursorCount).sum ≤ 255
      case neg => simp [guard,enough,failure]
      simp only [guard,enough,if_true]
      cases sizes : lengths (descriptor Header.readU32 octet) h.routines data with
      | none => rfl
      | some p =>
        obtain ⟨entries,code⟩ := p
        let ns := entries.map Descriptor.size
        have suffix := (sizes_suffix h.routines data entries code sizes).trans second
        have drop : wire.drop (wire.length-code.length)=code := by obtain ⟨pre,rfl⟩ := suffix; simp
        have ref := split_eq wire ns (wire.length-code.length) (Nat.sub_le ..)
        rw [drop] at ref
        simp only [Option.map_none] at ref
        simp only [Option.bind_some]
        cases win : split wire.length (wire.length-code.length) ns with
        | none => rw [win] at ref; rw [←ref]; rfl
        | some p =>
          obtain ⟨r,m⟩ := p; rw [win,Option.map_some] at ref
          have starts : positions (wire.length-code.length) (entries.map Descriptor.size) = (m.start,r.map Span.start) :=
            split_positions win
          rw [←ref]
          simp only [Option.bind_some,pure,Option.map_some,starts,Plan.materialize]
          <;> rfl


structure Facts (d : ReleaseDirectory.Directory) (limit : Nat) : Prop where
  arities : d.arities.length=d.routines.length
  returns : d.returns.length=d.routines.length
  starts : d.starts.2.length=d.routines.length
  banks : d.banks.length≤64
  routines : d.routines.length≤255
  cursors : d.cursorBanks.length≤255
  start : ∀ (i n : Nat), d.starts.2[i]?=some n → n<limit

private theorem split_facts {limit pc : Nat} {ns : List Nat} {prev : Option Span}
    {rs : List Span} {main : Span} (ok : split limit pc ns prev = some (rs,main))
    (earlier : ∀ x ∈ prev, x.start<limit) :
    rs.length=ns.length ∧ ∀ x ∈ rs, x.start<limit := by
  induction ns generalizing pc prev rs with
  | nil => cases ok; simp
  | cons n ns ih =>
    simp only [split,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,guarded,span,chosen,⟨rest,m⟩,rec,done⟩ := ok
    cases done
    have valid : span.start<limit := by
      by_cases zero : n = 0
      · simp [inheritBody,zero] at chosen
        exact earlier span chosen
      · simp [inheritBody,zero] at chosen
        rw [←chosen]
        have fit : pc+n≤limit := by apply Classical.byContradiction; intro h; simp [guard,h,failure] at guarded
        dsimp; omega
    obtain ⟨len,good⟩ := ih rec (by simpa using valid)
    exact ⟨congrArg Nat.succ len,by simpa [valid] using good⟩

theorem facts {program : Bytes} {d : ReleaseDirectory.Directory} {cost : Nat}
    (ok : ReleaseDirectory.parse program=some (d,cost)) : Facts d program.length := by
  let w := program.map UInt8.toFin
  change layout w=some (d,cost) at ok
  rw [←parse_eq] at ok
  obtain ⟨⟨p,k⟩,got,eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  simp only [parse,bind,Option.bind_eq_some_iff] at got
  obtain ⟨⟨h,tail⟩,header,⟨bs,used,data⟩,bankRead,_,bounded,⟨ds,code⟩,read,⟨rs,main⟩,spans,done⟩ := got
  cases done
  have width := (Compute.header_valid header).2.1
  have count (n : Nat) (src : Wire) (rows : List Descriptor)
      (hit : lengths (descriptor Header.readU32 octet) n src=some (rows,code)) : rows.length=n := by
    induction n generalizing src rows with
    | zero => cases hit; rfl
    | succ n ih =>
      simp only [lengths,bind,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,⟨_,_⟩,more,last⟩ := hit
      cases last
      exact congrArg Nat.succ (ih _ _ more)
  have bindings (xs : List Bank) (i : Nat) :
      ((xs.zipIdx i).flatMap fun (b,id) => List.replicate b.cursorCount id.toUInt8).length =
      (xs.map Bank.cursorCount).sum := by
    induction xs generalizing i with
    | nil => rfl
    | cons b xs ih => simp only [List.zipIdx_cons,List.flatMap_cons,List.length_append,List.length_replicate,ih,
        List.map_cons,List.sum_cons]
  have bankCount (n start : Nat) (src : Wire) (slots : List Bank)
      (hit : bankTable Header.readU32 place n start src = some (slots,used,data)) : slots.length=n := by
    induction n generalizing src start slots with
    | zero => cases hit; rfl
    | succ n ih =>
      simp only [bankTable,bind,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,_,_,_,_,⟨_,_,_⟩,more,last⟩ := hit
      cases last
      exact congrArg Nat.succ (ih _ _ _ more)
  have amount := count _ _ _ read
  obtain ⟨num,bounds⟩ := split_facts spans (by simp)
  rw [List.length_map] at num
  refine ⟨by simp [Plan.materialize,num],by simp [Plan.materialize,num],by simp [Plan.materialize],
    Nat.le_trans (Nat.le_of_eq (bankCount _ _ _ _ bankRead)) (Compute.header_valid header).1,
    by simp [Plan.materialize,num,amount,width],?_,?_⟩
  · simp only [Plan.materialize,ReleaseDirectory.Directory.cursorBanks,bindings]
    apply Classical.byContradiction; intro h
    simp [guard,h,failure] at bounded
  · intro i n hit
    change (rs.map Span.start)[i]?=some n at hit
    rw [List.getElem?_map] at hit
    obtain ⟨s,present,rfl⟩ := Option.map_eq_some_iff.mp hit
    simpa [w] using bounds s (List.mem_of_getElem? present)

end RegScript.NanoBase.DirectorySpans
