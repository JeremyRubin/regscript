import RegScript.Nano.Transaction.TimelockOpcode
import RegScript.Nano.Signature.State
import RegScript.CValueSlice

namespace RegScript.NanoBase.WalkTransaction
open ControlBranch CandidateProbe OperandFrame ReleaseMachine VM

private theorem byte_unsigned (xs : Bytes) (idx : Nat) (j : Fin 8) (h : idx<xs.length) :
    xs[xs.length-1-idx].toBitVec.getLsbD j.val=(unsigned xs).testBit (8*idx+j.val) := by
  have k : xs.length-1-idx<xs.length := by omega
  have bit := congrArg (fun b : UInt8 => b.toBitVec.getLsbD j.val) (bigEndian_byte (unsigned xs) xs.length _ k)
  simp only [bigEndian_unsigned] at bit
  rw [bit]
  change (BitVec.ofNat 8 ((unsigned xs) >>> (8*(xs.length-1-(xs.length-1-idx))))).getLsbD j.val=_
  rw [BitVec.getLsbD_ofNat,Nat.testBit_shiftRight]
  simp [j.isLt,show xs.length-1-(xs.length-1-idx)=idx by omega,Nat.add_comm]

theorem siteWord_eq (row : Layout Width m) (f : Frame m) (fits : (valueOf row f).length≤4) (i : Fin 32) :
    ((siteWord (valueOf row f).length i).read (row.get f))=(unsigned (valueOf row f)).testBit i.val := by
  let xs := valueOf row f
  have smallSize : xs.length≤4 := fits
  let j : Fin 8 := ⟨i.val%8,by omega⟩
  by_cases inside : i.val/8<xs.length
  · let idx := xs.length-1-i.val/8
    have live : idx<xs.length := by dsimp [idx];omega
    have room : idx<520 := by omega
    have fromRow := WalkEqual.row_byte row f idx live j room
    have word := byte_unsigned xs (i.val/8) j inside
    change _=(unsigned xs).testBit i.val
    rw [siteWord,if_pos inside,WalkFields.payload,dif_pos ⟨room,j.isLt⟩]
    exact fromRow.symm.trans (word.trans (congrArg (unsigned xs).testBit (by dsimp [j];omega)))
  · rw [siteWord,if_neg inside]
    have small := unsigned_lt xs
    have exp : 256^xs.length=2^(8*xs.length) := (Nat.pow_mul 2 8 xs.length).symm
    rw [exp] at small
    have bound : unsigned xs<2^i.val := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
    exact (Nat.testBit_lt_two_pow bound).symm

private theorem unchanged (a : Layout n m) (b : Layout k m) (free : before a b) (f : Frame m) (x : Frame k) :
    a.get (b.put f x)=a.get f := by funext i;simp [Layout.get,Layout.put,free i]

/-- Decode up to four live big-endian bytes and apply the actual C
cache transition. Larger operands fail. Every pin outside the cache
work area survives, including the mounted meter and machine store. -/
theorem explicit_value (w : Layout width m) (f : Frame m) :
    let xs := valueOf (valueRow w) f
    let cache := SiteCache.physical (site w) (mask w) (slot w)
    if xs.length≤4 then ∃ g,eval (explicitValue w) f=some g ∧
      cache g=CSource.Sighash.select (cache f) (unsigned xs).toUInt32 ∧ ∀ j,w.localPin j=none → g j=f j
    else eval (explicitValue w) f=none := by
  let row := valueRow w
  let xs := valueOf row f
  let cache := SiteCache.physical (site w) (mask w) (slot w)
  have bound := value_length row f
  change if xs.length≤4 then _ else _
  by_cases fits : xs.length≤4
  · rw [if_pos fits]
    let selected := fun i => (siteWord xs.length i).read (row.get f)
    let base := (nextSite w).put f selected
    let out := (site w).put (if ∀ i,(site w).get base i=(nextSite w).get base i then base
      else (mask w).put base (fun _ => false)) ((nextSite w).get base)
    have same : cache base=cache f := by
      apply cache_eq_of_view; simp only [cache,SiteCache.physical_view,SiteCache.view,base,unchanged _ _ (site_next w),
        unchanged _ _ (mask_next w),unchanged _ _ (slot_next w _)]
    have bits_ : (⟨bits ((nextSite w).get base)⟩ : UInt32)=(unsigned xs).toUInt32 := by
      apply UInt32.toBitVec_inj.mp;apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [bits_at _ ⟨k,hk⟩,show (nextSite w).get base=selected by exact Layout.get_put ..]
      change (siteWord xs.length ⟨k,hk⟩).read (row.get f)=(BitVec.ofNat 32 (unsigned xs)).getLsbD k
      rw [BitVec.getLsbD_ofNat]
      simpa only [hk,decide_true,Bool.true_and] using siteWord_eq row f fits ⟨k,hk⟩
    have changed : run (change w) base=some out := change_eq _ _
    have eqn := change_source w base
    rw [changed,Option.map_some,Option.some.injEq] at eqn
    change (cache out).view=(CSource.Sighash.select (cache base) ⟨bits ((nextSite w).get base)⟩).view at eqn
    rw [same,bits_] at eqn
    refine ⟨out,?_,cache_eq_of_view eqn,?_⟩
    · rw [explicitValue,eval]
      change (if number f (rowSize row.pin)≤4 then run ((row.load (nextSite w) (siteWord (number f (rowSize row.pin))) _).seq _) f else none)=_
      rw [bound,if_pos fits,run,Layout.load_all row (nextSite w) (row_next w),Option.bind_some];exact changed
    · intro j off
      simp only [out,Layout.put,off_site w j off]
      split <;> simp [base,Layout.put,off_mask w j off,off_next w j off]
  · rw [if_neg fits,explicitValue,eval]
    change (if number f (rowSize row.pin)≤4 then _ else none)=_
    rw [bound,if_neg fits]

end RegScript.NanoBase.WalkTransaction
