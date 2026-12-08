import RegScript.WireFuel
import RegScript.ScanPrefix
import RegScript.SignatureSite

namespace RegScript.Native
open Wire VM

private def Fits (layout : SiteLayout) (limit : Nat) : Prop :=
  layout.width ≤ limit ∧ ∀ i, layout.index = some i → i < limit

private theorem Fits.weaken {s : SiteLayout} {a b : Nat} (h : Fits s a) (le : a ≤ b) :
    Fits s b := ⟨Nat.le_trans h.1 le, fun i hi => Nat.lt_of_lt_of_le (h.2 i hi) le⟩

private theorem Fits.append {s t : SiteLayout} {a b : Nat} (hs : Fits s a) (ht : Fits t b) :
    Fits (s.append t) (a + b) := by
  refine ⟨Nat.add_le_add hs.1 ht.1, ?_⟩
  intro i h
  cases left : s.index with
  | some j =>
    simp [SiteLayout.append, left] at h
    have := hs.2 j left
    omega
  | none =>
    cases right : t.index with
    | none => simp [SiteLayout.append, left, right] at h
    | some j =>
      simp [SiteLayout.append, left, right] at h
      have := ht.2 j right
      have := hs.1
      omega

private theorem unit_fits (p : Prop) [Decidable p] :
    Fits ⟨1, if p then some 0 else none⟩ 1 := by
  by_cases p <;> simp [Fits, *]

private theorem repeat_fits (count : UInt8) (ords : List UInt8) (inner : SiteLayout)
    (limit : Nat) (h : Fits inner limit) :
    Fits ⟨count.toNat * inner.width, do
      let i ← inner.index
      let j ← (ords.map UInt8.toNat).head?
      return j * inner.width + i⟩ (256 * limit) := by
  have c := count.toNat_lt
  refine ⟨Nat.mul_le_mul (by omega) h.1, ?_⟩
  intro i found
  cases pos : inner.index with
  | none => simp [pos] at found
  | some j =>
    cases ords with
    | nil => simp [pos] at found
    | cons o rest =>
      simp [pos] at found
      have innerIndex := h.2 j pos
      have small : o.toNat ≤ 255 := by have := o.toNat_lt; omega
      have := Nat.mul_le_mul small h.1
      omega

/-- Bound the expanded instruction counter and any selected ordinal offset
by the number of physical bytes and the remaining REPEAT nesting depth. -/
private theorem range_fits (fuel pc di dl : Nat) (bytes : Bytes) (code : List Instr)
    (parsed : scanRange fuel pc di dl bytes [] = .program code) (target : Nat)
    (ords : List UInt8) :
    Fits (codeLayout target (ords.map UInt8.toNat) code) (bytes.length * 256 ^ (4 - dl)) := by
  induction fuel generalizing pc di dl bytes code ords with
  | zero =>
    cases bytes <;> simp [scanRange] at parsed
    subst code
    simp [codeLayout, Fits]
  | succ fuel ih =>
    cases bytes with
    | nil =>
      simp [scanRange] at parsed
      subst code
      simp [codeLayout, Fits]
    | cons header tail =>
      rw [scanRange] at parsed
      cases fr : frame header tail with
      | none => simp [fr] at parsed
      | some f =>
        have room := frame_pendingBytes_le _ _ _ fr
        let scale := 256 ^ (4 - dl)
        have positive : 0 < scale := Nat.pow_pos (by decide)
        cases f with
        | success => simp [fr] at parsed
        | op args rest =>
          simp only [fr] at parsed
          obtain ⟨suffix, hs, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
          have tailFits := ih _ _ _ _ _ hs ords
          change rest.length ≤ tail.length at room
          have cap := Nat.mul_le_mul_right scale room
          apply ((unit_fits (pc = target)).append tailFits).weaken
          change _ ≤ (tail.length + 1) * scale
          rw [Nat.add_mul, Nat.one_mul]
          change 1 + rest.length * scale ≤ _
          omega
        | loop count body rest =>
          simp only [fr] at parsed
          split at parsed
          · contradiction
          · rename_i depth
            cases hb : scanRange fuel (pc + 3) di (dl + 1) body [] <;> simp only [hb] at parsed
            case malformed => contradiction
            case success => contradiction
            case program bodyCode =>
              obtain ⟨suffix, hs, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
              have inner := ih _ _ _ _ _ hb ords.tail
              have repeated := repeat_fits count ords _ _ inner
              have tailFits := ih _ _ _ _ _ hs ords
              rw [List.map_tail] at repeated
              apply (repeated.append tailFits).weaken
              change body.length + rest.length ≤ tail.length at room
              have power : scale = 256 ^ (4 - (dl + 1)) * 256 := by
                dsimp [scale]
                rw [show 4 - dl = (4 - (dl + 1)) + 1 by omega, Nat.pow_succ]
              have cap := Nat.mul_le_mul_right scale room
              simp only [Nat.add_mul] at cap
              change 256 * (body.length * 256 ^ (4 - (dl+1))) + rest.length * scale ≤
                (tail.length + 1) * scale
              rw [Nat.mul_comm 256, Nat.mul_assoc, ← power, Nat.add_mul, Nat.one_mul]
              omega
        | branch sel size yes no rest =>
          simp only [fr] at parsed
          split at parsed
          · contradiction
          · cases hy : scanRange fuel (pc + size) (di + 1) dl yes [] <;> simp only [hy] at parsed
            case malformed => contradiction
            case success => contradiction
            case program y =>
              cases hn : scanRange fuel (pc + size + yes.length) (di + 1) dl no [] <;>
                simp only [hn] at parsed
              case malformed => contradiction
              case success => contradiction
              case program n =>
                obtain ⟨suffix, hs, rfl⟩ := (scanRange_cons_program_iff ..).mp parsed
                have arms := (ih _ _ _ _ _ hy ords).append (ih _ _ _ _ _ hn ords)
                have head : Fits ⟨1, none⟩ 1 := by simp [Fits]
                apply ((head.append arms).append (ih _ _ _ _ _ hs ords)).weaken
                change yes.length + no.length + rest.length ≤ tail.length at room
                have cap := Nat.mul_le_mul_right scale room
                simp only [Nat.add_mul] at cap
                change 1 + (yes.length * scale + no.length * scale) + rest.length * scale ≤
                  (tail.length + 1) * scale
                rw [Nat.add_mul, Nat.one_mul]
                omega

/-- The uint64 counters used by the native layout pass can represent the
reference width and index on every admitted wire, even for arbitrary byte
ordinals. The separate uint32 SIGSITE admission test still applies. -/
theorem siteLayout_fits_uint64 (wire : Bytes) (code : List Instr)
    (parsed : scan wire = .program code) (size : wire.length ≤ 4000000)
    (target : Nat) (ordinals : List UInt8) :
    let layout := codeLayout target (ordinals.map UInt8.toNat) code
    layout.width < 2^64 ∧ ∀ i, layout.index = some i → i < 2^64 := by
  have h := range_fits wire.length 0 0 0 wire code parsed target ordinals
  have cap := Nat.mul_le_mul_right (256 ^ 4) size
  have fits : 4000000 * 256 ^ 4 < 2 ^ 64 := by decide
  exact ⟨Nat.lt_of_le_of_lt h.1 (Nat.lt_of_le_of_lt cap fits),
    fun i hi => Nat.lt_trans (h.2 i hi) (Nat.lt_of_le_of_lt cap fits)⟩

/-- Close a measured REPEAT body or add the copies before the selected
ordinal. The multiplication is shared by the two native layout counters. -/
@[export regscript_add_layout_copies]
def addLayoutCopies (start body : UInt64) (copies : UInt8) : UInt64 :=
  start + body * copies.toUInt64

theorem addLayoutCopies_exact (start body : UInt64) (copies : UInt8)
    (whole : start.toNat ≤ 4000000 * 256^4) (nested : body.toNat ≤ 4000000 * 256^3) :
    (addLayoutCopies start body copies).toNat = start.toNat + body.toNat * copies.toNat := by
  have count : copies.toNat ≤ 255 := by have := copies.toNat_lt; omega
  have bound := Nat.mul_le_mul nested count
  have product : body.toNat * copies.toNat < 2^64 := by omega
  have sum : start.toNat + body.toNat * copies.toNat < 2^64 := by omega
  simp [addLayoutCopies, UInt64.toNat_add, UInt64.toNat_mul,
    Nat.mod_eq_of_lt product, Nat.mod_eq_of_lt sum]

end RegScript.Native
