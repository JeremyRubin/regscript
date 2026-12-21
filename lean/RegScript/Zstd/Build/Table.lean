import RegScript.Zstd.Build.Stores

namespace RegScript.Zstd.BuildFse
open RestrictedC.Verifier (Program)

/-- The caller supplies a frequency prefix and a separate writable
table. The initial symbols may be arbitrary, including in the tail. -/
def run (log : Nat) (freq : List Int) (initial : Array Nat) (p : Program) : Option Table := do
  let c ← read p
  let size ← tableSize log c.size
  guard (size ≤ initial.size)
  let init ← prepare c.init 0 size freq
  let edits ← scatter c size init.high freq
  let prefixSymbols := store edits (initial.extract 0 init.high)
  complete c.finish log size init.next (prefixSymbols ++ init.tail.toArray)

def invoke (log : Nat) (freq : List Int) (initial : Array Nat) : Option Table := do
  let (false,p) ← CSource.Clang.readDeclaration RestrictedC.buildProgram.tree | none
  run log freq initial p

/-- Normalized distributions used by read_fse and the predefined
sequence tables, including the capacity of the local next array. -/
structure Valid (log : Nat) (freq : List Int) : Prop where
  lo : 5 ≤ log
  hi : log ≤ 9
  cap : freq.length ≤ 53
  range : Fits freq (2^log)
  active : 2 ≤ (freq.filter (· != 0)).length
  total : (positive freq).length + (rare freq).length = 2^log

private def placed (log : Nat) (freq : List Int) :=
  store ((ZstdFse.spread log (positive freq).length).zip (positive freq))
    (Array.replicate (positive freq).length 0)

private theorem native {log : Nat} {freq : List Int} (valid : Valid log freq) :
    nativeBuildFse log freq = (do
      let result ← forIn (placed log freq ++ (rare freq).toArray)
        ((freq.map Int.natAbs).toArray,#[]) (reference log)
      return ⟨log,result.2⟩) := by
  have range : freq.all (fun f => -1 ≤ f && f ≤ ZstdFse.size log) = true := by
    simp only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact valid.range
  have total := valid.total
  unfold positive rare at total
  rw [nativeBuildFse_eq,buildFse_eq,wireBuildFse,buildWith]
  simp only [guard,range,valid.lo,valid.hi,valid.active,↓reduceIte,and_self,bind,pure,Option.bind_some]
  simp only [ZstdFse.size,total,↓reduceIte,Option.bind_some]
  change (do
    let symbols ← forIn ((ZstdFse.spread log (positive freq).length).zip (positive freq))
        (Array.replicate (positive freq).length 0) symbol
    let result ← forIn (symbols ++ (rare freq).toArray)
        ((freq.map Int.natAbs).toArray,#[]) (reference log)
    return Table.mk log result.2) = _
  rw [store_eq]
  rfl

/-- All three passes complete for every normalized supported input.
In particular, no successful table depends on an initial symbol. -/
theorem run_eq {log : Nat} {freq : List Int} (valid : Valid log freq)
    (initial : Array Nat) (room : 2^log ≤ initial.size) :
    ∃ t, run log freq initial imported.program = some t ∧ nativeBuildFse log freq = some t := by
  have total := valid.total
  have limit : 2^log ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) valid.hi
  have prepared := prepare_eq (s := 0) (high := 2^log) (by simpa using valid.cap)
    valid.range limit (by omega)
  have edits := scatter_eq valid.lo valid.hi valid.cap valid.range total
  have order := (ZstdFse.fill_eq valid.lo valid.hi total).2
  have prefixSize : (initial.extract 0 (2^log - (rare freq).length)).size =
      (positive freq).length := by rw [Array.size_extract]; omega
  obtain ⟨same,active⟩ := store_independent prefixSize
    (b := Array.replicate (positive freq).length 0) (by simp) order
  have shape : (placed log freq).size = (positive freq).length := by simp [placed,store_size]
  obtain ⟨size,live⟩ := live_table valid.range total shape active
  obtain ⟨result,actual,spec⟩ := complete_eq valid.hi (by simpa using valid.cap) size live
  refine ⟨⟨log,result.2⟩,?_,?_⟩
  · have body : read imported.program = some code := (Option.some_get _).symm
    simp only [run,body,tableSize_eq valid.hi,guard,room,↓reduceIte,bind,pure,
      Option.bind_some,prepared,edits,same]
    exact actual
  · rw [native valid,spec]
    rfl

theorem build_fse {log : Nat} {freq : List Int} (valid : Valid log freq)
    (initial : Array Nat) (room : 2^log ≤ initial.size) :
    ∃ t, invoke log freq initial = some t ∧ nativeBuildFse log freq = some t := by
  rw [invoke,parsed]
  exact run_eq valid initial room

theorem of_native {log : Nat} {freq : List Int} {t : Table}
    (cap : freq.length ≤ 53) (ok : nativeBuildFse log freq = some t)
    (initial : Array Nat) (room : 2^log ≤ initial.size) :
    invoke log freq initial = some t := by
  have valid : Valid log freq := by
    rw [nativeBuildFse_eq] at ok
    simp only [buildFse,buildWith,bind,Option.bind_eq_some_iff] at ok
    obtain ⟨_,bounds,_,range,_,active,_,total,_⟩ := ok
    simp [guard] at bounds range active total
    refine ⟨bounds.1,bounds.2,cap,range,active,?_⟩
    simpa [positive,rare,ZstdFse.size] using total
  obtain ⟨_,actual,spec⟩ := build_fse valid initial room
  exact actual.trans (spec.symm.trans ok)

open Lean in
run_cmd do
  for name in [``parsed,``run_eq,``build_fse,``of_native] do
    for ax in ← collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in build_fse proof {name}"

end RegScript.Zstd.BuildFse
