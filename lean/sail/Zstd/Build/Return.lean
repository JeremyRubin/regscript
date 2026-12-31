import Zstd.Build.Reader
import Zstd.Build.Run

/-! Return to the caller of read_fse after executing the linked builder.
    Decode the four-byte entries directly from the resulting memory. -/
namespace RegScript.RV64.SailProof.ZstdOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Verifier

def Build.TableAt (p : Nat) (m : RAM) (table : Zstd.Table) : Prop :=
  table.entries.size = 2^table.log ∧
    ∀ i e, table.entries[i]? = some e →
      readLE m 2 (p + 4 * i) = e.base ∧ readLE m 1 (p + 4 * i + 2) = e.symbol ∧
      readLE m 1 (p + 4 * i + 3) = e.bits

namespace Fse

structure Storage (domain : Nat → Prop) (w : Registers) (m : RAM) : Prop extends BuilderSpace domain w where
  logMapped : Mapped domain 4 (w 12)
  logBound : w 12+4 ≤ 2^64
  data : w 2 ≤ src w m ∨ src w m + size w m ≤ w 2-320
  dst : w 11 + 4 * 2^(w 13) ≤ src w m ∨ src w m + size w m ≤ w 11
  away : w 12+4 ≤ src w m ∨ src w m + size w m ≤ w 12
  cur : w 10+16 ≤ src w m ∨ src w m + size w m ≤ w 10
  separate : w 12+4 ≤ w 10 ∨ w 10+16 ≤ w 12

def Success (domain : Nat → Prop) (s : Cpu) (pc : Nat) (w : Registers) (m : RAM)
    (table : Zstd.Table) (left : Nat) :=
  ∃ n final, Returned domain s n pc w final 1 ∧ Build.TableAt (w 11) final table ∧
    readLE final 4 (w 12) = table.log ∧ table.log ≤ w 13 ∧ left < size w m ∧
    readLE final 8 (w 10) = src w m + size w m - left ∧ readLE final 8 (w 10+8) = left ∧
    (∀ i, src w m ≤ i → i < src w m + size w m → final i = m i) ∧
    (∀ i, (i < w 2-320 ∨ w 2 ≤ i) → (i < w 10 ∨ w 10+16 ≤ i) → (i < w 12 ∨ w 12+4 ≤ i) →
      (i < w 11 ∨ w 11 + 4 * 2^(w 13) ≤ i) → final i = m i)

def ReaderReturn (domain : Nat → Prop) (w : Registers) (m : RAM) (pc : Nat)
    (input : ByteArray) (decoded : Option (Zstd.Table × ByteArray)) (back : Cpu) : Prop :=
  match decoded with
  | none => ∃ n b, Returned domain back n pc w b 0 ∧
      (∀ i, w 10 ≤ i → i < w 10+16 → b i = m i) ∧
        (∀ i, (i < w 2-320 ∨ w 2 ≤ i) → (i < w 12 ∨ w 12+4 ≤ i) → b i = m i)
  | some (table,rest) => ∃ left, rest = input.extract (input.size-left) input.size ∧
      Success domain back pc w m table left

variable {domain : Nat → Prop} {w t z : Registers} {m b : RAM} {counts : Array Int}
  {s : Cpu} {fuel pc : Nat} {table : Zstd.Table}

theorem BuilderInput.finish (call : BuilderInput domain w m t z b) (h : ReaderInput domain w m)
    (space : Storage domain w m) (link : w 1 = address pc) (limit : log w m ≤ w 13)
    (valid : Zstd.BuildFse.Valid (log w m) counts.toList)
    (acc : Accounts w z (committedInput z b) counts)
    (expected : Zstd.buildFse (log w m) counts.toList = some table)
    (hit : Link.AtPC text domain s fuel ZstdPC.buildFse (buildRegs z ZstdPC.readFse) (committedInput z b)) :
    Success domain s pc w m table (z 9) := by
  have mem := space.toBuilderSpace
  obtain ⟨frame,data⟩ := call.frame valid acc mem limit
  obtain ⟨k,u,a,actual,kept,ret,keep,result,depth,entries,size⟩ :=
    frame.run data (show buildRegs z ZstdPC.readFse 1 = address (ZstdPC.readFse+191) from rfl) hit
  have eq := Option.some.inj (result.symm.trans expected)
  subst actual
  obtain ⟨stable,next,left⟩ := call.intact mem limit h keep
  have done := returnAfterBuilder h.frame link call.state.fixed stable ret (fun i _ => kept i)
  have := call.state.endPtr
  have := call.state.consumed
  refine ⟨_,a,done,⟨by rw [depth]; exact size,?_⟩,?_,by omega,by omega,by omega,left,?_,?_⟩
  · intro i e found
    rw [← call.args.1]
    exact entries i e found
  · rw [depth]
    exact call.storedLog mem limit h keep space.separate
  · exact call.source mem limit h keep space.data space.dst space.away space.cur
  intro i lo cur out dst
  have := h.frame.top
  have := Nat.pow_le_pow_right (by decide : 0 < 2) limit
  have stack : buildRegs z ZstdPC.readFse 2 = sp w := call.state.fixed.stack
  have away : i < sp w+14 ∨ sp w+120 ≤ i := by omega
  rw [keep i (by unfold Build.sp; omega) (by rw [call.args.1]; omega),
    committedInput.keep (by rw [call.state.cursor]; exact cur),call.state.keep i away,
    initRAM.keep w m i away out]
  exact saved.outside h.frame i (by omega)

end Fse

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
