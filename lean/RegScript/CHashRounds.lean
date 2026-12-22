import RegScript.Execute
import RegScript.SLHFields

namespace RegScript.VM.CCrypto

/-- Scalar planning oracles for the C handlers after segment resolution. -/
@[export regscript_vector_cost]
def vectorCost (bytes : UInt16) (parts : UInt8) : UInt32 :=
  (bytes.toUInt32 + 72) / 64 + (parts.toUInt32 + 7) / 8

@[export regscript_chain_cost]
def chainCost (pre : UInt16) (parts width size rounds : UInt8) : UInt32 :=
  let setup := 1 + (parts.toUInt32 + 9) / 8
  if rounds = 0 then setup else
    setup + pre.toUInt32 / 64 +
      rounds.toUInt32 * ((pre.toUInt32 % 64 + width.toUInt32 + size.toUInt32 + 72) / 64)

@[export regscript_path_cost]
def pathCost (parent : UInt16) (size depth : UInt8) (leaf : Bool) : UInt32 :=
  1 + (depth.toUInt32 + 9) / 8 + depth.toUInt32 * ((parent.toUInt32 + 72) / 64 + 1) +
    (if leaf then (parent.toUInt32 - size.toUInt32 + 72) / 64 + 1 else 0)

theorem vectorCost_correct (len : UInt16) (parts : UInt8) :
    (vectorCost len parts).toNat = blocks len.toNat + units parts.toNat := by
  have := len.toNat_lt
  have := parts.toNat_lt
  simp [vectorCost, blocks, units]
  omega

theorem chainCost_correct (pre : UInt16) (parts width size rounds : UInt8) :
    (chainCost pre parts width size rounds).toNat =
      let setup := 1 + units (parts.toNat + 2)
      if rounds = 0 then setup else setup + pre.toNat / 64 +
        rounds.toNat * blocks (pre.toNat % 64 + width.toNat + size.toNat) := by
  have p := pre.toNat_lt
  have c := parts.toNat_lt
  have w := width.toNat_lt
  have n := size.toNat_lt
  have r := rounds.toNat_lt
  have b : blocks (pre.toNat % 64 + width.toNat + size.toNat) ≤ 10 := by unfold blocks; omega
  have lim := Nat.mul_le_mul (Nat.le_of_lt r) b
  simp only [blocks] at b lim
  by_cases zero : rounds = 0 <;>
    simp (disch := omega) [chainCost, zero, units, blocks, Nat.mod_eq_of_lt] <;> omega

theorem pathCost_correct (parent : UInt16) (size depth : UInt8) (leaf : Bool)
    (sized : size.toNat ≤ parent.toNat) :
    (pathCost parent size depth leaf).toNat =
      1 + units (2 + depth.toNat) + depth.toNat * (blocks parent.toNat + units 5) +
        (if leaf then blocks (parent.toNat - size.toNat) + units 4 else 0) := by
  have p := parent.toNat_lt
  have d := depth.toNat_lt
  have n := size.toNat_lt
  have b : blocks parent.toNat + 1 ≤ 1027 := by unfold blocks; omega
  have lim := Nat.mul_le_mul (Nat.le_of_lt d) b
  have ub : size.toUInt32 ≤ parent.toUInt32 := UInt32.le_iff_toNat_le.mpr (by simpa using sized)
  simp only [blocks] at b lim
  cases leaf <;>
    simp (disch := omega) [pathCost, units, blocks, UInt32.toNat_sub_of_le _ _ ub, Nat.mod_eq_of_lt] <;> omega

/-- Count the digest blocks recorded in PATH telemetry. -/
@[export regscript_path_blocks]
def pathBlocks (parent : UInt16) (size depth : UInt8) (leaf : Bool) : UInt32 :=
  depth.toUInt32 * ((parent.toUInt32 + 72) / 64) +
    (if leaf then (parent.toUInt32 - size.toUInt32 + 72) / 64 else 0)

theorem pathBlocks_correct (parent : UInt16) (size depth : UInt8) (leaf : Bool)
    (sized : size.toNat ≤ parent.toNat) :
    (pathBlocks parent size depth leaf).toNat =
      depth.toNat * blocks parent.toNat + (if leaf then blocks (parent.toNat - size.toNat) else 0) := by
  have p := parent.toNat_lt
  have d := depth.toNat_lt
  have b : blocks parent.toNat ≤ 1026 := by unfold blocks; omega
  have lim := Nat.mul_le_mul (Nat.le_of_lt d) b
  have ub : size.toUInt32 ≤ parent.toUInt32 := UInt32.le_iff_toNat_le.mpr (by simpa using sized)
  simp only [blocks] at b lim
  cases leaf <;>
    simp (disch := omega) [pathBlocks, blocks, UInt32.toNat_sub_of_le _ _ ub, Nat.mod_eq_of_lt] <;> omega

/-- At the byte-vector boundary, successful segment collection fixes the
data passed to SHA-256 and the exact post-collection charge. -/
theorem vector_after_segments (ctx : Context) (iter : Option Nat) (header n cnt : UInt8)
    (sels : Bytes) (st next : Machine) (parts : List Bytes) (len : UInt16) (k : UInt8)
    (family : header.toNat / 16 = 1) (width : 1 ≤ n.toNat ∧ n.toNat ≤ 32)
    (collected : segments st iter cnt sels = some (parts,next))
    (length : parts.flatten.length = len.toNat) (count : parts.length = k.toNat) :
    base ctx 0 iter header (n :: cnt :: sels) st = (do
      guard (len.toNat ≤ 1024)
      let paid ← next.debit (vectorCost len k).toNat
      paid.write (header.toNat % 16) (← hashN ctx n.toNat parts.flatten)) := by
  simp at length
  simp [base, family, width, collected, length, count, vectorCost_correct, guard]

/-- After all CHAIN parameters are resolved and validated, this is the only
remaining work charge before the reference WOTS+ chain and destination write. -/
theorem chain_after_segments (ctx : Context) (iter : Option Nat) (dst : Nat)
    (s a stop packed cnt : UInt8) (sels state start : Bytes) (st next : Machine)
    (parts : List Bytes) (len : UInt16) (k w n rounds : UInt8)
    (getState : st.source iter s = some state) (getStart : st.source iter a = some start)
    (collected : segments st iter cnt sels = some (parts,next))
    (length : parts.flatten.length = len.toNat) (count : parts.length = k.toNat)
    (width : packed.toNat / 32 + 1 = w.toNat) (size : packed.toNat % 32 + 1 = n.toNat)
    (span : stop.toNat - unsigned start = rounds.toNat)
    (valid : state.length = n.toNat ∧ start.length ≤ 8 ∧ unsigned start ≤ stop.toNat ∧
      stop.toNat ≤ 256 ^ w.toNat ∧ k.toNat + 2 ≤ 64 ∧ len.toNat + w.toNat + n.toNat ≤ 1024) :
    chain ctx iter dst s a stop packed cnt sels st = (do
      let paid ← next.debit (chainCost len k w n rounds).toNat
      paid.write dst (← chainRounds ctx parts.flatten w.toNat n.toNat (unsigned start) rounds.toNat state)) := by
  rcases valid with ⟨hs,ha,hi,hm,hk,hl⟩
  simp at length
  have slots : k.toNat ≤ 62 := by omega
  have zero : rounds.toNat = 0 ↔ rounds = 0 := UInt8.toNat_inj (a := rounds) (b := 0)
  simp [chain, getState, getStart, collected, length, count, width, size, span, hs, ha, hi,
    hm, slots, hl, chainCost_correct, guard, zero]

/-- Checked PATH parameters determine the prepayment before consumption of
the node and siblings. Individual digest and write failures still propagate. -/
theorem path_after_operands (ctx : Context) (iter : Option Nat) (dst : Nat)
    (p i mode packed nodeSel : UInt8) (pre index : Bytes) (st : Machine)
    (parent : UInt16) (w n depth : UInt8) (leaf : Bool)
    (getPrefix : st.source iter p = some pre) (getIndex : st.source iter i = some index)
    (width : packed.toNat / 32 + 1 = w.toNat) (size : packed.toNat % 32 + 1 = n.toNat)
    (levels : mode.toNat % 128 = depth.toNat) (hashLeaf : decide (mode.toNat ≥ 128) = leaf)
    (bytes : pre.length + 2 * w.toNat + 2 * n.toNat = parent.toNat)
    (valid : index.length ≤ 8 ∧ unsigned index < 256 ^ w.toNat ∧ parent.toNat ≤ 1024) :
    path ctx iter dst p i mode packed nodeSel st = (do
      let paid ← st.debit (pathCost parent n depth leaf).toNat
      let (node, next) ← if nodeSel == 0xff then paid.read n.toNat else do
        let value ← paid.source iter nodeSel
        guard (value.length == n.toNat)
        pure (value, paid)
      let initial ← if leaf then
        hashN ctx n.toNat (pre ++ bigEndian 0 w.toNat ++ bigEndian (unsigned index) w.toNat ++ node)
        else pure node
      let (root, final) ← pathLevels ctx pre w.toNat n.toNat 0 (unsigned index)
        depth.toNat initial next
      final.write dst root) := by
  rcases valid with ⟨idx, fits, cap⟩
  have sized : n.toNat ≤ parent.toNat := by omega
  cases leaf <;> simp_all [path, pathCost_correct parent n depth _ sized, guard]
  simp [show ¬128 ≤ mode.toNat by omega]

/-- Every counter on the C digest fallback has the round byte in its last lane. -/
theorem chain_counter (round : UInt8) (padding : Nat) :
    bigEndian round.toNat (padding + 1) = List.replicate padding 0 ++ [round] := by
  have z (n : Nat) : unsigned (List.replicate n 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, unsigned_cons, ih]
  have value := bigEndian_unsigned (List.replicate padding 0 ++ [round])
  have single : unsigned [round] = round.toNat := by simp [unsigned]
  simpa [unsigned_append, z, single] using value

/-- A trace of callback responses fixes the chain result and its first
failed digest. The claim applies to every number of rounds. -/
theorem chain_trace (ctx : Context) (pre : Bytes) (width size rounds first fail : Nat)
    (state : Nat → Bytes)
    (reply : ∀ j, first ≤ j → j < first + rounds →
      hashN ctx size (pre ++ bigEndian j width ++ state j) =
        if j = fail then none else some (state (j + 1))) :
    chainRounds ctx pre width size first rounds (state first) =
      if first ≤ fail ∧ fail < first + rounds then none else some (state (first + rounds)) := by
  induction rounds generalizing first with
  | zero => simp [chainRounds]
  | succ n ih =>
    rw [chainRounds, reply first (by omega) (by omega)]
    by_cases bad : first = fail
    · simp [bad]
    · have later := ih (first + 1) (fun j lo hi => reply j (by omega) (by omega))
      simp only [if_neg bad] at *
      have finish : first + 1 + n = first + (n + 1) := by omega
      have same : first + 1 ≤ fail ↔ first ≤ fail := by omega
      simpa [finish, same] using later

/-- PATH visits siblings in stream order and chooses child order from the
current low index bit. The next level uses the quotient by two. -/
theorem path_trace (ctx : Context) (pre : Bytes) (width size depth level fail : Nat)
    (node sibling : Nat → Bytes) (machine : Nat → Machine) (index : Nat → Nat)
    (read : ∀ h, level ≤ h → h < level + depth →
      (machine h).read size = some (sibling h, machine (h+1)))
    (advance : ∀ h, level ≤ h → h < level + depth → index (h+1) = index h / 2)
    (reply : ∀ h, level ≤ h → h < level + depth →
      hashN ctx size (pre ++ bigEndian (h+1) width ++ bigEndian (index (h+1)) width ++
        (if index h % 2 == 0 then node h ++ sibling h else sibling h ++ node h)) =
          if h + 1 = fail then none else some (node (h+1))) :
    pathLevels ctx pre width size level (index level) depth (node level) (machine level) =
      if level < fail ∧ fail ≤ level + depth then none
      else some (node (level + depth), machine (level + depth)) := by
  induction depth generalizing level with
  | zero => simp [pathLevels]
  | succ n ih =>
    have within : level < level + (n + 1) := by omega
    have next := advance level (by omega) within
    have response := reply level (by omega) within
    rw [pathLevels, read level (by omega) within]
    change (hashN ctx size (pre ++ bigEndian (level+1) width ++ bigEndian (index level / 2) width ++
        (if index level % 2 == 0 then node level ++ sibling level else sibling level ++ node level)) >>=
      fun parent => pathLevels ctx pre width size (level + 1) (index level / 2) n parent
        (machine (level + 1))) = _
    rw [← next, response]
    by_cases bad : level + 1 = fail
    · simp [bad, show level < fail by omega, show fail ≤ level + (n+1) by omega]
    · have later := ih (level + 1) (fun h lo hi => read h (by omega) (by omega))
        (fun h lo hi => advance h (by omega) (by omega))
        (fun h lo hi => reply h (by omega) (by omega))
      have finish : level + 1 + n = level + (n + 1) := by omega
      have same : level + 1 < fail ↔ level < fail := by omega
      simpa [bad, finish, same] using later

end RegScript.VM.CCrypto
