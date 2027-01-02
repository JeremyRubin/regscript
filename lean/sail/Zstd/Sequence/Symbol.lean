import Zstd.Sequence.Site

/-! Single-symbol sequence tables consume one byte for any alphabet.
    An empty cursor fails before the load. A rejected symbol has already
    advanced the cursor. Reuse checks the history flag and consumes no input. -/
namespace RegScript.RV64.SailProof.ZstdOp.Table

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {w : Registers} {m : RAM}
  {pc fuel x src n : Nat} {input : ByteArray}

private theorem readAway {p size addr val : Nat}
    (away : p+n ≤ addr ∨ addr+size ≤ p) :
    readLE (storeLE m size addr val) n p = readLE m n p :=
  read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))

private theorem installed.table (small : x < 256)
    (away : w 12+4 ≤ logAddress w ∨ logAddress w+4 ≤ w 12) :
    Build.TableAt (w 12) (installed w m x) ⟨0,#[⟨0,x,0⟩]⟩ ∧
      readLE (installed w m x) 4 (logAddress w) = 0 := by
  unfold installed
  refine ⟨⟨rfl,?_⟩,read_store _ _ _ _ (by decide)⟩
  intro i e found
  have idx := (Array.getElem?_eq_some_iff.mp found).choose
  change i < 1 at idx
  have : i = 0 := by omega
  subst i
  have eq : e = ⟨0,x,0⟩ := Option.some.inj found.symm
  subst e
  simp only [Nat.mul_zero,Nat.add_zero]
  refine ⟨?_,?_,?_⟩
  · rw [readAway,readAway,readAway,read_store] <;> omega
  · rw [readAway,readAway,read_store] <;> omega
  rw [readAway,read_store] <;> omega

private theorem installed.keep {i : Nat} (row : i < w 12 ∨ w 12+4 ≤ i)
    (log : i < logAddress w ∨ logAddress w+4 ≤ i) :
    installed w m x i = m i := by
  unfold installed
  repeat rw [store_outside _ _ _ _ _ (by omega)]

private theorem installed.cursor (limit : src+1 < 2^64) (len : n < 2^64)
    (row : w 11+16 ≤ w 12 ∨ w 12+4 ≤ w 11)
    (log : w 11+16 ≤ logAddress w ∨ logAddress w+4 ≤ w 11) :
    readLE (installed w (taken w m src n) x) 8 (w 11) = src+1 ∧
      readLE (installed w (taken w m src n) x) 8 (w 11+8) = n-1 := by
  unfold installed taken
  constructor
  · rw [readAway,readAway,readAway,readAway,readAway,read_store] <;> omega
  rw [readAway,readAway,readAway,readAway,read_store] <;> omega

private theorem Site.oneCursor (site : Site domain w m input) (mode : w 14 = 1) :
    Cursor domain w m (source w m) input.size := by
  have := site.frame
  have := site.data
  have := site.fits
  exact ⟨site.index,mode,by omega,site.cursor,rfl,site.len⟩

private theorem Site.oneInput (site : Site domain w m input) (mode : w 14 = 1)
    (pos : 0 < input.size) : SymbolInput domain w m (source w m) input.size := by
  have span : 0x1118 ≤ rodata.length := by decide +kernel
  have base : dataAddress = 0x1bca0 := rfl
  have := site.index
  have := site.below
  have := site.above
  have := site.frame
  have := site.data
  have := site.fits
  exact ⟨site.oneCursor mode,by omega,by omega,by omega,
    (fun i lo hi => site.mapped i lo (by omega)),by omega,
    (Constants.release site.rom site.index).symbols,by omega⟩

private theorem Site.installed (site : Site domain w m input) (pos : 0 < input.size)
    (small : x < 256) :
    let z := installed w (taken w m (source w m) input.size) x
    Kept w m z ∧ Build.TableAt (w 12) z ⟨0,#[⟨0,x,0⟩]⟩ ∧ readLE z 4 (logAddress w) = 0 ∧
      readLE z 8 (w 11) = source w m+1 ∧ readLE z 8 (w 11+8) = input.size-1 := by
  have := site.frame
  have := site.work
  have := site.fits
  have := site.index
  have cap : 4 ≤ capacity (w 13) := by
    have := Nat.two_pow_pos (maxLog (w 13))
    unfold capacity
    omega
  have addr : logAddress w = w 10+w 13*4+12 := rfl
  have layout : logAddress w+4 ≤ w 12 := by omega
  dsimp only
  refine ⟨?_,(installed.table small (.inr layout)).1,(installed.table small (.inr layout)).2,
    installed.cursor (by omega) (by omega) (.inl (by omega)) (.inl (by omega))⟩
  intro i _ cur log row
  exact (installed.keep (by omega) log).trans (taken.keep cur)

theorem Site.symbol (site : Site domain w m input) (link : w 1 = address pc)
    (hit : Link.AtPC text domain s fuel ZstdPC.table w m) (mode : w 14 = 1) :
    Result domain w m pc input
      (if input.size = 0 ∨ alphabet (w 13) ≤ Zstd.byteAt input 0 then none
       else some (⟨0,#[⟨0,Zstd.byteAt input 0,0⟩]⟩,input.extract 1 input.size)) s := by
  by_cases empty : input.size = 0
  · rw [if_pos (.inl empty)]
    have cur := site.oneCursor mode
    rw [empty] at cur
    obtain ⟨r,same,no,back⟩ := zstd_sequence_table.missingSymbol verifier_image hit cur link
    exact ⟨_,r,m,same,back,fun _ _ _ _ _ => rfl,no⟩
  have pos : 0 < input.size := by omega
  have first : readLE m 1 (source w m) = Zstd.byteAt input 0 := by
    have val : (m (source w m)).toNat = Zstd.byteAt input 0 := site.bytes 0 pos
    simp [readLE,val]
  have target : Target w := by
    have := site.dest
    have := site.index
    have := site.work
    exact ⟨by omega,by unfold logAddress; omega⟩
  obtain ⟨r,same,status,done⟩ :=
    zstd_sequence_table.singleTable verifier_image hit link (site.oneInput mode pos) target
  rw [first] at status done
  by_cases valid : Zstd.byteAt input 0 < alphabet (w 13)
  · rw [if_neg (by omega)]
    rw [if_pos valid] at done
    rw [decide_eq_true valid] at status
    have small : Zstd.byteAt input 0 < 256 := by rw [← first]; exact read_fits m 1 _
    obtain ⟨keep,table,log,ptr,len⟩ := site.installed pos small
    refine ⟨_,r,_,same,done,keep,status,table,log,Nat.zero_le _,?_,?_,?_,?_⟩
    · rw [ByteArray.size_extract]; omega
    · rw [show input.size - (input.extract 1 input.size).size = 1 by
        rw [ByteArray.size_extract]; omega]
    · rw [ptr,ByteArray.size_extract]; omega
    rw [len,ByteArray.size_extract]; omega
  rw [if_pos (by omega)]
  rw [if_neg valid] at done
  rw [decide_eq_false valid] at status
  exact ⟨_,r,_,same,done,fun _ _ cur _ _ => taken.keep cur,status⟩

theorem Site.reuse (site : Site domain w m input) (link : w 1 = address pc)
    (hit : Link.AtPC text domain s fuel ZstdPC.table w m) (mode : w 14 = 3) :
    Result domain w m pc input none s := by
  have := site.data
  have := site.fits
  obtain ⟨r,same,status,done⟩ := zstd_sequence_table.repeatTable verifier_image hit link mode
    (by omega) (fun i lo hi => site.header i (by omega) (by omega))
  rw [site.fresh mode,Nat.zero_mod] at status
  exact ⟨_,r,m,same,done,fun _ _ _ _ _ => rfl,status⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Table
