import RegScript.Nano.Directory.Spans
import RegScript.ReleaseBatch

namespace RegScript.NanoBase.DirectoryPosition
open ReleaseDirectory DirectorySpans

/-- The source directory reader with its unread suffix represented by
an absolute cursor into the authenticated buffer. -/
def read (wire : Wire) (pos : Nat) : Option (Nat × Nat) :=
  (Header.readU32 (wire.drop pos)).map fun (n,rest) => (n,wire.length-rest.length)

private theorem suffix {wire rest : Wire} {n : Nat} (h : Header.readU32 wire=some (n,rest)) : rest <:+ wire := by
  unfold Header.readU32 at h
  cases r : Compute.readUleb 5 wire with
  | none => simp [r] at h
  | some p =>
    obtain ⟨v,bs⟩ := p
    by_cases ok : v<2^32
    · simp [r,Option.filter_some,ok] at h
      obtain ⟨_,rfl⟩ := h
      exact ⟨Compute.uleb v,(Compute.read_canonical r).symm⟩
    · simp [r,Option.filter_some,ok] at h

theorem read_eq (wire : Wire) (pos : Nat) :
    (read wire pos).map (fun (n,next) => (n,wire.drop next)) = Header.readU32 (wire.drop pos) := by
  unfold read
  cases h : Header.readU32 (wire.drop pos) with
  | none => rfl
  | some p =>
    obtain ⟨n,rest⟩ := p
    have tail := (suffix h).trans (List.drop_suffix pos wire)
    have cut : wire.drop (wire.length-rest.length)=rest := by obtain ⟨pre,rfl⟩ := tail; simp
    simp only [Option.map_some,cut]

def banks (wire : Wire) : Nat → Nat → Nat → Option (List Bank × Nat × Nat)
  | 0,used,pos => some ([],used,pos)
  | k+1,used,pos => do
    let (c,pos) ← read wire pos
    let (amount,pos) ← read wire pos
    let b ← place used c amount
    let (bs,used,next) ← banks wire k (used+amount*b.stride) pos
    return (b::bs,used,next)

theorem banks_eq (wire : Wire) (k used pos : Nat) :
    (banks wire k used pos).map (fun (bs,a,p) => (bs,a,wire.drop p)) =
      bankTable Header.readU32 place k used (wire.drop pos) := by
  induction k generalizing pos used with
  | zero => rfl
  | succ k ih =>
    rw [banks,bankTable,← read_eq]
    cases h : read wire pos with
    | none => rfl
    | some p =>
      obtain ⟨c,i⟩ := p
      simp only [Option.map_some,bind,Option.bind_some]
      rw [←read_eq]
      cases q : read wire i with
      | none => rfl
      | some p =>
        obtain ⟨n,j⟩ := p
        simp only [Option.map_some,Option.bind_some]
        cases b : place used c n with
        | none => rfl
        | some slot =>
          simp only [Option.bind_some]
          rw [←ih]
          cases result : banks wire k (used+n*slot.stride) j with
          | none => rfl | some out => obtain ⟨bs,a,p⟩ := out; rfl

def item (wire : Wire) (pos : Nat) : Option (Descriptor × Nat) := do
  let (field,p) ← read wire pos
  let (d,tail) ← extension field (wire.drop p)
  return (d,wire.length-tail.length)

theorem item_eq (wire : Wire) (pos : Nat) :
    (item wire pos).map (fun (d,p) => (d,wire.drop p)) =
      descriptor Header.readU32 octet (wire.drop pos) := by
  rw [item,descriptor_eq,←read_eq]
  cases word : read wire pos with
  | none => rfl
  | some pair =>
    obtain ⟨field,p⟩ := pair
    simp only [bind,Option.bind_some,Option.map_some]
    cases opt : extension field (wire.drop p) with
    | none => rfl
    | some q =>
      obtain ⟨d,tail⟩ := q
      have suff := (extension_suffix opt).trans (List.drop_suffix p wire)
      have same : wire.drop (wire.length-tail.length)=tail := by obtain ⟨pre,rfl⟩ := suff; simp
      simp only [Option.bind_some,pure,Option.map_some,same]

def sizes (wire : Wire) : Nat → Nat → Option (List Descriptor × Nat)
  | 0,pos => some ([],pos)
  | k+1,pos => do
    let (n,i) ← item wire pos
    let (ns,pos) ← sizes wire k i
    return (n::ns,pos)

theorem sizes_eq (wire : Wire) (k pos : Nat) :
    (sizes wire k pos).map (fun (ns,p) => (ns,wire.drop p)) = lengths (descriptor Header.readU32 octet) k (wire.drop pos) := by
  induction k generalizing pos with
  | zero => rfl
  | succ k ih =>
    rw [sizes,lengths,←item_eq]
    cases h : item wire pos with
    | none => rfl
    | some pair =>
      obtain ⟨n,i⟩ := pair
      simp only [Option.map_some,bind,Option.bind_some]
      rw [←ih]
      cases result : sizes wire k i with
      | none => rfl | some p => obtain ⟨ns,last⟩ := p; rfl

theorem read_bound (wire : Wire) (pos v next : Nat) (h : read wire pos = some (v,next)) : next≤wire.length := by
  unfold read at h
  obtain ⟨⟨_,rest⟩,_,eq⟩ := Option.map_eq_some_iff.mp h
  cases eq; exact Nat.sub_le .. 

theorem banks_bound (wire : Wire) (k used pos : Nat) (bs : List Bank) (arena next : Nat)
    (ok : banks wire k used pos = some (bs,arena,next)) (fit : pos ≤ wire.length) :
    next ≤ wire.length := by
  induction k generalizing used pos bs arena next with
  | zero => cases ok; exact fit
  | succ k ih =>
    simp only [banks,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨_,_⟩,_,⟨_,_⟩,amount,_,_,⟨_,_,_⟩,rec,last⟩ := ok
    cases last
    exact ih _ _ _ _ _ rec (read_bound _ _ _ _ amount)

theorem sizes_bound (wire : Wire) (k pos : Nat) (ns : List Descriptor) (next : Nat)
    (ok : sizes wire k pos=some (ns,next)) (fit : pos≤wire.length) : next≤wire.length := by
  induction k generalizing pos ns next with
  | zero => cases ok; exact fit
  | succ k ih =>
    simp only [sizes,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨⟨n,i⟩,read_,⟨ks,p⟩,rec,last⟩ := ok
    cases last
    simp only [item,bind,Option.bind_eq_some_iff] at read_
    obtain ⟨⟨_,_⟩,_,⟨_,_⟩,_,done⟩ := read_
    cases done
    exact ih _ _ _ rec (Nat.sub_le ..)

def after (wire : Wire) (hdr : Compute.Header) (pos : Nat) : Option (Plan × Nat) := do
  let (bs,arena,pos) ← banks wire hdr.banks 0 pos
  guard ((bs.map Bank.cursorCount).sum ≤ 255)
  let (ns,pos) ← sizes wire hdr.routines pos
  let (rs,main) ← DirectorySpans.split wire.length pos (ns.map Descriptor.size)
  return (⟨hdr,bs,arena,rs,main,ns⟩,hdr.banks+hdr.routines)

def parse (wire : Wire) : Option (Plan × Nat) := do
  let (hdr,rest) ← Compute.readHeader wire
  after wire hdr (wire.length-rest.length)

theorem parse_eq (wire : Wire) : parse wire=DirectorySpans.parse wire := by
  unfold parse DirectorySpans.parse
  cases h : Compute.readHeader wire with
  | none => rfl
  | some p =>
    obtain ⟨hdr,rest⟩ := p
    have suffix : rest <:+ wire := (SizedHeader.tail_eq wire hdr rest h).1 ▸ List.drop_suffix ..
    have at_ : wire.drop (wire.length-rest.length)=rest := by obtain ⟨pre,rfl⟩ := suffix; simp
    simp only [bind,Option.bind_some,after]
    have first := banks_eq wire hdr.banks 0 (wire.length-rest.length)
    rw [at_] at first
    rw [←first]
    cases b : banks wire hdr.banks 0 (wire.length-rest.length) with
    | none => rfl
    | some p =>
      obtain ⟨bs,a,i⟩ := p
      simp only [Option.bind_some,Option.map_some]
      by_cases enough : (bs.map Bank.cursorCount).sum ≤ 255
      case neg => simp [guard,enough,failure]
      simp only [guard,enough,if_true]
      rw [←sizes_eq]
      cases lengths_ : sizes wire hdr.routines i with
      | none => rfl
      | some p =>
        obtain ⟨ns,k⟩ := p
        have fit := banks_bound _ _ _ _ _ _ _ b (Nat.sub_le ..)
        have small := sizes_bound wire hdr.routines i ns k lengths_ fit
        simp only [Option.bind_some,Option.map_some,List.length_drop,Nat.sub_sub_self small]

theorem source (wire : Wire) :
    (parse wire).map (fun (p,k) => (p.materialize wire,k)) = ReleaseDirectory.layout wire := by
  rw [parse_eq,DirectorySpans.parse_eq]

end RegScript.NanoBase.DirectoryPosition
