import RegScript.Nano.Admission.Entry

namespace RegScript.NanoBase.EntryProgram
open Std.Tactic.BVDecide PooledEntry

def Shape.ofInput (e : Input) : Shape :=
  ⟨e.stream.length,e.transmittedLength,e.control.length,e.annex.map List.length⟩

theorem physical_eq (e : Input) : (Shape.ofInput e).physical = e.physical := by
  cases e with
  | mk stream decoded transmitted control annex => cases annex <;> rfl

def heads (e : Input) : UInt8 × UInt8 :=
  (e.control.headD 0, (e.annex.getD []).headD 0)

private theorem head_eq (xs : List UInt8) (b : UInt8) (h : b ≠ 0) :
    (xs.headD 0 == b) = (xs.head? == some b) := by
  cases xs <;> simp [Ne.symm h]

private theorem guard_eq (e : Input) (t : UInt32) :
    ((Shape.ofInput e).usable && (heads e).1 == 0xdb &&
      (!(Shape.ofInput e).annexLength.isSome || (heads e).2 == 0x50) &&
      e.decoded.length ≤ limit (Shape.ofInput e) && t.toNat ≤ 16000000) =
      e.admissible t := by
  have ann : (!(Shape.ofInput e).annexLength.isSome || (heads e).2 == 0x50) =
      e.annex.all (fun bs => bs.head? == some 0x50) := by
    cases h : e.annex with
    | none => simp [Shape.ofInput,heads,h]
    | some xs => simpa only [Shape.ofInput,heads,h,Option.map_some,Option.isSome_some,
        Option.getD_some,Bool.not_true,Bool.false_or,Option.all_some] using head_eq xs 0x50 (by decide)
  rw [ann]
  simp only [Shape.usable,limit,physical_eq,heads,head_eq _ 0xdb (by decide)]
  change _ = (decide (e.physical ≤ 4000000) && decide (e.decoded.length ≤ 4000000) &&
    e.annex.all (fun bs => bs.head? == some 0x50) && decide (e.control.length ≤ 4097) &&
    e.control.length % 32 == 1 && e.control.head? == some 0xdb && decide (t.toNat ≤ 16000000) &&
    decide (e.decoded.length ≤ 16*e.physical))
  simp only [Shape.ofInput,Nat.le_min,Bool.decide_and]
  ac_rfl

def unpack (v : BitVec 65) : Option Receipt :=
  if v.getLsbD 64 then some {spent := ⟨v.extractLsb' 32 32⟩,remaining := ⟨v.extractLsb' 0 32⟩}
  else none

private theorem unpack_some (spent left : BitVec 32) :
    unpack (1#1 ++ (spent ++ left)) = some {spent := ⟨spent⟩, remaining := ⟨left⟩} := by
  have high : (1#1 ++ (spent ++ left)).getLsbD 64 = true := by bv_normalize
  have lo : (1#1 ++ (spent ++ left)).extractLsb' 0 32 = left := by bv_normalize
  have mid : (1#1 ++ (spent ++ left)).extractLsb' 32 32 = spent := by bv_normalize
  simp only [unpack,high,if_true,lo,mid]

theorem expected_entry (e : Input) (t : UInt32) :
    unpack (expected (Shape.ofInput e) (heads e).1 (heads e).2 e.decoded.length t.toNat 0) =
    (if e.admissible t then PooledEntry.atEntry e.decoded.length t else none) := by
  rw [expected,guard_eq,PooledEntry.atEntry_eq]
  simp only [Nat.add_zero,Compute.entry]
  by_cases admiss : e.admissible t = true
  · simp only [admiss,Bool.true_and,if_true,decide_eq_true_eq]
    split <;> rename_i funded
    · rw [unpack_some]
      erw [if_pos funded]
      have fits := UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt funded t.toNat_lt)
      have ord : ((e.decoded.length+7)/8).toUInt32 ≤ t := by
        simpa [UInt32.le_iff_toNat_le,fits] using funded
      have left : (t.toNat-((e.decoded.length+7)/8)).toUInt32 = t-((e.decoded.length+7)/8).toUInt32 := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_sub_of_le _ _ ord,fits,UInt32.toNat_ofNat_of_lt']
        exact Nat.lt_of_le_of_lt (Nat.sub_le ..) t.toNat_lt
      exact congrArg (fun r => some (Receipt.mk ((e.decoded.length+7)/8).toUInt32 r 0 0 0)) left
    · erw [if_neg funded]; rfl
  · simp [admiss,unpack]

/-- Debit the directory from the receipt produced by the imported pooled
entry, retaining all counters and rejecting an insufficient balance. -/
def directoryReceipt (pre : Receipt) (cost : Nat) : Option Receipt :=
  if cost ≤ pre.remaining.toNat then
    some {pre with spent := (pre.spent.toNat+cost).toUInt32, remaining := (pre.remaining.toNat-cost).toUInt32}
  else none

/-- Charging both stages on the 65-bit port gives the same funding
decision and every counter as charging the imported entry first. -/
theorem expected_directory (e : Input) (t : UInt32) (cost : Nat) :
    unpack (expected (Shape.ofInput e) (heads e).1 (heads e).2 e.decoded.length t.toNat cost) =
    (if e.admissible t then (atEntry e.decoded.length t).bind (directoryReceipt · cost) else none) := by
  rw [expected,guard_eq,atEntry_eq]
  let size := (e.decoded.length+7)/8
  change (unpack (if e.admissible t && decide (size+cost≤t.toNat) then _ else 0)) =
    (if e.admissible t then (if size≤t.toNat then some _ else none).bind _ else none)
  by_cases allowed : e.admissible t=true
  · simp only [allowed,if_true,Bool.true_and,decide_eq_true_eq]
    by_cases first : size≤t.toNat
    · rw [if_pos first,Option.bind_some]
      have fits := UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt first t.toNat_lt)
      have le : size.toUInt32≤t := by simpa [UInt32.le_iff_toNat_le,fits] using first
      simp only [directoryReceipt,show Compute.entry e.decoded.length = size from rfl,UInt32.toNat_sub_of_le _ _ le,
        show size.toUInt32.toNat=size from fits]
      by_cases funded : size+cost≤t.toNat
      · rw [if_pos funded,unpack_some,if_pos (by omega)]
        have sub : t.toNat-(size+cost)=t.toNat-size-cost := by omega
        rw [sub];rfl
      · rw [if_neg funded,if_neg (by omega)];rfl
    · rw [if_neg first,if_neg (by omega)];rfl
  · simp [allowed,unpack]

private def expr (s : Shape) := result s (.var 0) (.var 1) (.var 2) (.var 3) (.const 0)
private def args (e : Input) (t : UInt32) : BVExpr.Assignment :=
  .branch 2 (.branch 1 (.leaf ⟨(heads e).1.toBitVec⟩) (.leaf ⟨(heads e).2.toBitVec⟩))
    (.branch 3 (.leaf ⟨BitVec.ofNat 32 e.decoded.length⟩) (.leaf ⟨t.toBitVec⟩))

/-- The C wrapper rejects oversized decoded spans, including lengths
outside the circuit's uint32 interface. -/
def initial (e : Input) (t : UInt32) : Option Receipt :=
  if e.decoded.length < 2^32 then
    unpack ((Circuit.wordProgram (expr (Shape.ofInput e))).compute (args e t))
  else none

theorem initial_eq (e : Input) (t : UInt32) :
    initial e t = if e.admissible t then PooledEntry.atEntry e.decoded.length t else none := by
  by_cases fits : e.decoded.length < 2^32
  · simp only [initial,fits,if_true,Circuit.compute_eq,expr,result_eq]
    change unpack (expected _ _ _ (e.decoded.length%2^32) t.toNat 0) = _
    rw [Nat.mod_eq_of_lt fits]
    exact expected_entry e t
  · have bound : e.admissible t = false := by
      cases h : e.admissible t with
      | false => rfl
      | true =>
        rw [← guard_eq] at h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        have small := Nat.le_trans h.1.2 (Nat.min_le_left 4000000 _)
        omega
    simp [initial,fits,bound]

private def packed (e : Input) (t : UInt32) :=
  unpack (expected (Shape.ofInput e) (heads e).1 (heads e).2 e.decoded.length t.toNat 0)

@[csimp] private theorem initial_packed : initial = packed := by
  funext e t; rw [initial_eq,packed,expected_entry]

end RegScript.NanoBase.EntryProgram
