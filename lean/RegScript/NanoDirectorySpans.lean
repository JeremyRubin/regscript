import RegScript.NanoSizedHeader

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
  ⟨p.header,p.banks,p.bankBytes,p.routines.map (·.bytes wire),p.main.bytes wire⟩

/-- Each routine advances the code cursor. The unconsumed suffix is main,
including an empty main when the last definition ends at the limit. -/
def split (limit start : Nat) : List Nat → Option (List Span × Span)
  | [] => some ([],⟨start,limit-start⟩)
  | n::ns => do
    guard (start+n≤limit)
    let (r,m) ← split limit (start+n) ns
    return (⟨start,n⟩::r,m)

theorem split_eq (wire : Wire) (ns : List Nat) (start : Nat) (fits : start ≤ wire.length) :
    (split wire.length start ns).map (fun (r,m) => (r.map (·.bytes wire),m.bytes wire)) =
      splitBodies ns (wire.drop start) := by
  induction ns generalizing start with
  | nil =>
    change some ([],ReleaseDirectory.bytes ((wire.drop start).take (wire.length-start))) = _
    rw [←List.length_drop,List.take_length]; rfl
  | cons n ns ih =>
    by_cases ok : start+n≤wire.length
    · have room : n ≤ (wire.drop start).length := by simp; omega
      simp only [split,splitBodies,ok,room,guard,if_true,bind,List.drop_drop]
      have ref := ih (start+n) ok
      cases hr : split wire.length (start+n) ns with
      | none => rw [hr] at ref; rw [←ref]; rfl
      | some p =>
        obtain ⟨r,m⟩ := p
        rw [hr,Option.map_some] at ref
        rw [←ref]; rfl
    · have room : ¬n ≤ (wire.drop start).length := by simp; omega
      simp only [split,splitBodies,ok,room,guard,if_false,failure,bind,Option.bind_none,Option.map_none]

private theorem u32_suffix {wire rest : Wire} {n : Nat} (ok : Header.readU32 wire = some (n,rest)) : rest <:+ wire := by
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

private theorem banks_suffix (count used : Nat) (wire : Wire) (bs : List Bank) (arena : Nat) (endWire : Wire)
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
    rcases Option.bind_eq_some_iff.mp tail with ⟨_,_,more⟩
    rcases Option.bind_eq_some_iff.mp more with ⟨⟨ns,code⟩,recRead,fin⟩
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
            simp only [Option.bind_some]
            cases win : split wire.length (wire.length-code.length) ns with
            | none => rw [win] at ref; rw [←ref]; rfl
            | some p =>
              obtain ⟨r,m⟩ := p; rw [win,Option.map_some] at ref
              rw [←ref]; rfl
        · simp only [Option.bind_some,guard,good,if_false,failure,Option.bind_none,Option.map_none]

end RegScript.NanoBase.DirectorySpans
