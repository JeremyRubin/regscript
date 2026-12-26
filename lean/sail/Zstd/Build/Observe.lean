import Zstd.Build.Default

/-! Read the published outputs directly from the sequential Sail state
    at the return PC. Each observation stays inside the RV64 address
    space and leaves the CPU unchanged. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier LeanRV64D LeanRV64D.Defs Sail.ConcurrencyInterfaceV1

noncomputable section

def ReadsValue (s : Cpu) (p width value : Nat) : Prop :=
  p + width ≤ 2^64 ∧ ∃ v : BitVec (8 * width), v.toNat = value ∧
    (PreSail.readBytes width p : SailM _) s = .ok (v, none) s

def ReadsTable (s : Cpu) (p log : Nat) (table : Zstd.Table) : Prop :=
  ReadsValue s log 4 table.log ∧
    ∀ i e, table.entries[i]? = some e →
      ReadsValue s (p + 4 * i) 2 e.base ∧ ReadsValue s (p + 4 * i + 2) 1 e.symbol ∧
      ReadsValue s (p + 4 * i + 3) 1 e.bits

variable {domain : Nat → Prop} {s t : Cpu} {w : Registers} {m a : RAM}
  {p n v log pc left capacity : Nat} {table : Zstd.Table}

private theorem observe (ram : Covers t a domain) (mapped : Mapped domain n p)
    (bound : p+n ≤ 2^64) (eq : readLE a n p = v) : ReadsValue t p n v :=
  ⟨bound,eq ▸ ram.read mapped⟩

theorem Build.TableAt.observe (rows : Build.TableAt p a table)
    (ram : Covers t a domain) (mapped : Mapped domain capacity p)
    (bound : p+capacity ≤ 2^64) (size : 4 * 2^table.log ≤ capacity)
    (output : Mapped domain 4 log) (fits : log+4 ≤ 2^64)
    (depth : readLE a 4 log = table.log) : ReadsTable t p log table := by
  refine ⟨ZstdOp.observe ram output fits depth,?_⟩
  intro i e get
  have lt := (Array.getElem?_eq_some_iff.mp get).choose
  rw [rows.1] at lt
  obtain ⟨base,symbol,bits⟩ := rows.2 i e get
  exact ⟨ZstdOp.observe ram (fun j lo hi => mapped j (by omega) (by omega)) (by omega) base,
    ZstdOp.observe ram (fun j lo hi => mapped j (by omega) (by omega)) (by omega) symbol,
    ZstdOp.observe ram (fun j lo hi => mapped j (by omega) (by omega)) (by omega) bits⟩

theorem Fse.Success.observe (ok : Fse.Success domain s pc w m table left)
    (h : Fse.ReaderInput domain w m) (space : Fse.Storage domain w m) :
    ∃ n t r, Link.Runs text n s t ∧ Ready t r (ptr pc) ∧ Preserved w r ∧ r 10 = 1 ∧
      ReadsTable t (w 11) (w 12) table ∧
      ReadsValue t (w 10) 8 (Fse.src w m + Fse.size w m - left) ∧
      ReadsValue t (w 10+8) 8 left := by
  obtain ⟨n,a,⟨r,kept,one,t,run,ready,ram⟩,rows,depth,limit,_,next,len,_⟩ := ok
  have := h.frame.bound
  have := space.dest
  have fits := Nat.pow_le_pow_right (by decide : 0 < 2) limit
  exact ⟨n,t,r,run,ready,kept,one,
    rows.observe ram space.table (by omega) (by omega) space.logMapped space.logBound depth,
    ZstdOp.observe ram (fun j lo hi => h.frame.cursor j (by omega) (by omega)) (by omega) next,
    ZstdOp.observe ram (fun j lo hi => h.frame.cursor j (by omega) (by omega)) (by omega) len⟩

theorem Block.FirstDefault.observe (ok : Block.FirstDefault w m a table)
    (space : Block.FirstStorage domain w m) (ram : Covers t a domain) :
    ReadsTable t (readLE m 8 (w 10)) (w 10+12) table := by
  have := space.bound
  have := space.dest
  exact ok.entries.observe ram space.table (by omega) (by rw [ok.depth]; decide)
    (fun j lo hi => space.header j (by omega) (by omega)) (by omega) ok.log

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
