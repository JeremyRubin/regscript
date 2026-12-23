import RegScript.CSource.Batch.Measure

namespace RegScript.CSource.BatchScratch
open ReleaseControl

/-- Permit at most k cursor slots without changing any payload or bank ids.
The restricted parser is used only to characterize a scan's observed peak. -/
def restricted (d : Directory) (k : Nat) : Directory :=
  {d with bankBytes := 520000 - min (520000-d.bankBytes) (4*k)}

private theorem available (d : Directory) (k : Nat) :
    520000-(restricted d k).bankBytes = min (520000-d.bankBytes) (4*k) := by
  simp only [restricted]
  omega

def width : Frame → Nat
  | .special a _ => atom a
  | _ => 0

private theorem readBound (routines banks free k : Nat) (wire rest : Bytes) (b : ReleaseBatch.Batch)
    (ok : ReleaseBatch.read routines banks free wire = some (b,rest)) :
    ReleaseBatch.read routines banks (min free (4*k)) wire =
      if b.banks.length ≤ k then some (b,rest) else none := by
  simp only [ReleaseBatch.read,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨raw,rem⟩,found,b',decoded,eq⟩ := ok
  cases eq
  simp only [ReleaseBatch.read,found,bind,Option.bind_some]
  simp only [ReleaseBatch.Raw.decode,bind,Option.bind_eq_some_iff] at decoded
  obtain ⟨u,room,u',ar,u'',ids,items,recs,eq⟩ := decoded
  cases eq
  have size : 4*raw.banks.length ≤ free := by
    by_cases h : 4*raw.banks.length ≤ free
    · exact h
    · simp [guard,h,failure] at room
  have minOk : 4*raw.banks.length ≤ min free (4*k) ↔ raw.banks.length ≤ k := by omega
  by_cases bound : raw.banks.length ≤ k
  · simp only [ReleaseBatch.Raw.decode,minOk,bound,ar,ids,recs,bind,Option.bind_some,if_true]; rfl
  · simp [ReleaseBatch.Raw.decode,guard,minOk,bound,failure]

private theorem bank_width (dst kind : Nat) (bs : Bytes) (f : Frame)
    (ok : bankFrame dst kind bs = some f) : width f = 0 := by
  cases f with
  | ordinary => rfl
  | special a r =>
    cases a <;> first | rfl | exact False.elim (ReleaseControl.bank_not_batch _ _ _ _ _ ok)

theorem frameBound (d : Directory) (k loops : Nat) (h : UInt8) (tail : Bytes) (f : Frame)
    (ok : frame d false loops h tail = some f) :
    frame (restricted d k) false loops h tail = if width f ≤ k then some f else none := by
  unfold frame at ok ⊢
  by_cases call : h = 0x5c <;> simp only [call, if_true, if_false] at ok ⊢
  · have same : width f = 0 := by
      cases tail with
      | nil => simp at ok
      | cons id rest =>
        simp [Option.bind_eq_some_iff] at ok
        obtain ⟨_,_,rfl⟩ := ok
        rfl
    rw [same,if_pos (Nat.zero_le _)]
    exact ok
  by_cases batch : h = 0x5d <;> simp only [batch, if_true, if_false] at ok ⊢
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨u,guarded,⟨b,rest⟩,got,eq⟩ := ok
    cases eq
    simp only [guarded,bind,Option.bind_some,restricted]
    rw [show 520000-(520000-min (520000-d.bankBytes) (4*k)) = min (520000-d.bankBytes) (4*k) from available d k,
      readBound _ _ _ _ _ _ _ got]
    by_cases cap : b.banks.length ≤ k <;> simp [width,atom,cap]
  by_cases cond : h = 0x53 <;> simp only [cond,if_true,if_false] at ok ⊢
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  by_cases hash : h.toNat / 16 = 1 <;> simp only [hash,if_true,if_false] at ok ⊢
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  by_cases constant : h.toNat / 16 = 2 <;> simp only [constant,if_true,if_false] at ok ⊢
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  by_cases digits : h.toNat / 16 = 9 <;> simp only [digits,if_true,if_false] at ok ⊢
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  by_cases reduction : h.toNat / 16 = 10 <;> simp only [reduction,if_true,if_false] at ok ⊢
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  by_cases equal : h.toNat / 16 = 12 <;> simp only [equal,if_true,if_false] at ok ⊢
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  by_cases slice : h.toNat / 16 = 3 <;> simp only [slice,if_true,if_false] at ok ⊢
  · simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  by_cases effect : h.toNat / 16 = 5 ∧ h ≠ 0x50
  · rw [if_pos effect] at ok ⊢
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  rw [if_neg effect] at ok ⊢
  by_cases base : h.toNat / 16 != 11
  · simp only [base,if_true] at ok ⊢
    simp only [bind,Option.bind_eq_some_iff] at ok
    obtain ⟨fr,read,eq⟩ := ok
    cases eq; simp [read,width]
  · simp only [base,if_false,Bool.false_eq_true] at ok ⊢
    cases tail with
    | nil => cases ok
    | cons kind args =>
      dsimp only at ok ⊢
      split at ok <;> rename_i policyMarker
      · rw [if_pos policyMarker]
        cases ok
        simp [width]
      rw [if_neg policyMarker]
      split at ok <;> rename_i bank
      · rw [if_pos bank,bank_width _ _ _ _ ok,if_pos (Nat.zero_le _)]
        exact ok
      · rw [if_neg bank]
        simp only [bind,Option.bind_eq_some_iff] at ok
        obtain ⟨fr,got,eq⟩ := ok
        cases eq; simp [got,width]

theorem rangeBound (d : Directory) (k fuel off : Nat) (depth : Depth) (wire : Bytes)
    (rev code : List Instr) (ok : scanRange d false fuel off depth wire rev = .code code) :
    peak rev ≤ k ∧ scanBytes (restricted d k) false fuel depth wire = .complete ↔ peak code ≤ k := by
  induction fuel generalizing off depth wire rev code with
  | zero =>
    cases wire with
    | nil => cases ok; simp [scanBytes,reverse]
    | cons => cases ok
  | succ fuel ih =>
    cases wire with
    | nil => cases ok; simp [scanBytes,reverse]
    | cons h tail =>
      simp only [scanRange] at ok
      simp only [scanBytes]
      cases rd : frame d false depth.loops h tail with
      | none => rw [rd] at ok; cases ok
      | some f =>
        rw [rd] at ok
        rw [frameBound _ _ _ _ _ _ rd]
        cases f with
        | special a rest =>
          rw [←ih _ _ _ _ _ ok]
          by_cases cap : atom a ≤ k <;> simp [width,peak,instruction,cap, Nat.max_le] <;> grind
        | ordinary fr =>
          simp only [width,Nat.zero_le,if_true]
          cases fr with
          | success => cases ok
          | op args rest => simpa [peak,instruction,atom] using ih _ _ _ _ _ ok
          | loop last body rest =>
            dsimp only at ok ⊢
            split at ok <;> try contradiction
            rename_i room
            rw [if_neg room]
            let inner := {depth with loops := depth.loops+1}
            cases child : scanRange d false fuel (off+3) inner body [] with
            | invalid | success => rw [show {depth with loops := depth.loops+1} = inner from rfl,child] at ok; cases ok
            | code xs =>
              rw [show {depth with loops := depth.loops+1} = inner from rfl,child] at ok
              have sub := ih _ _ _ _ _ child
              simp only [peak,Nat.zero_le,true_and] at sub
              rw [show {depth with loops := depth.loops+1} = inner from rfl,←ih _ _ _ _ _ ok]
              cases sc : scanBytes (restricted d k) false fuel inner body <;>
                simp [sc,peak,instruction,Nat.max_le] at sub ⊢ <;> grind
          | branch cond n yes no rest =>
            dsimp only at ok ⊢
            split at ok <;> try contradiction
            rename_i room
            rw [if_neg room]
            let inner := {depth with branches := depth.branches+1}
            cases l : scanRange d false fuel (off+n) inner yes [] with
            | invalid | success => rw [show {depth with branches := depth.branches+1} = inner from rfl,l] at ok; cases ok
            | code xs =>
              rw [show {depth with branches := depth.branches+1} = inner from rfl,l] at ok
              cases r : scanRange d false fuel (off+n+yes.length) inner no [] with
              | invalid | success => rw [r] at ok; cases ok
              | code ys =>
                rw [r] at ok
                have left := ih _ _ _ _ _ l
                have right := ih _ _ _ _ _ r
                simp only [peak,Nat.zero_le,true_and] at left right
                rw [show {depth with branches := depth.branches+1} = inner from rfl,←ih _ _ _ _ _ ok]
                cases t : scanBytes (restricted d k) false fuel inner yes <;>
                  cases f : scanBytes (restricted d k) false fuel inner no <;>
                  simp [t,f,peak,instruction,Nat.max_le] at left right ⊢ <;> grind

end RegScript.CSource.BatchScratch
