import RegScript.Nano.Admission.SizedHeader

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
deriving DecidableEq, Repr

def Plan.materialize (p : Plan) (wire : Wire) : ReleaseDirectory.Directory :=
  ⟨p.header,p.banks,p.bankBytes,p.routines.map (·.bytes wire),p.main.bytes wire,(p.main.start,p.routines.map Span.start)⟩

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

private theorem sizes_suffix (count : Nat) (wire : Wire) (sizes : List Nat) (rem : Wire)
    (ok : lengths Header.readU32 count wire = some (sizes,rem)) : rem <:+ wire := by
  induction count generalizing wire sizes rem with
  | zero => cases ok; simp
  | succ count ih =>
    simp only [lengths,bind] at ok
    rcases Option.bind_eq_some_iff.mp ok with ⟨⟨size,rest⟩,read,tail⟩
    rcases Option.bind_eq_some_iff.mp tail with ⟨⟨ns,code⟩,recRead,fin⟩
    cases fin; exact (ih _ _ _ recRead).trans (u32_suffix read)

def parse (wire : Wire) : Option (Plan × Nat) := do
  let (hdr,rest) ← Compute.readHeader wire
  let (banks,used,data) ← bankTable Header.readU32 ReleaseDirectory.place hdr.banks 0 rest
  let (n,ds) ← Header.readU32 data
  guard (n≤255)
  let (sizes,code) ← lengths Header.readU32 n ds
  let (spans,main) ← split wire.length (wire.length-code.length) sizes
  return (⟨hdr,banks,used,spans,main⟩,hdr.banks+n)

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
      cases count : Header.readU32 data with
      | none => rfl
      | some c =>
        obtain ⟨n,ds⟩ := c
        have third := (u32_suffix count).trans second
        by_cases good : n≤255
        · simp only [Option.bind_some,guard,good,if_true]
          cases sizes : lengths Header.readU32 n ds with
          | none => rfl
          | some p =>
            obtain ⟨ns,code⟩ := p
            have suffix := (sizes_suffix n ds ns code sizes).trans third
            have drop : wire.drop (wire.length-code.length)=code := by obtain ⟨pre,rfl⟩ := suffix; simp
            have ref := split_eq wire ns (wire.length-code.length) (Nat.sub_le ..)
            rw [drop] at ref
            simp only [Option.map_none] at ref
            simp only [Option.bind_some]
            cases win : split wire.length (wire.length-code.length) ns with
            | none => rw [win] at ref; rw [←ref]; rfl
            | some p =>
              obtain ⟨r,m⟩ := p; rw [win,Option.map_some] at ref
              have starts : positions (wire.length-code.length) ns = (m.start,r.map Span.start) :=
                split_positions win
              rw [←ref]
              simp only [Option.bind_some,pure,Option.map_some,starts,Plan.materialize]
              <;> rfl
        · simp only [Option.bind_some,guard,good,if_false,failure,Option.bind_none,Option.map_none]

end RegScript.NanoBase.DirectorySpans
