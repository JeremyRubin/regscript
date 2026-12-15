import RegScript.CSourceReleaseLayoutRange
import RegScript.CSourceReleaseExecStep
import RegScript.ReleaseSiteBounds

namespace RegScript.CSource.ReleaseLayout
open Driver Native ReleaseControl ReleaseSite
local instance : NatCast UInt64 := ⟨UInt64.ofNat⟩

/-- Executable finite interpretation of the C do/while. The public query
uses the physical scan bound already proved for this byte grammar. -/
def run (d : Directory) (wire : Bytes) : Nat → Step.State μ → Option (Step.State μ)
  | 0,_ => none
  | n+1,c => do
    let (tag,u) ← step d wire c
    match tag with
    | .complete => some u
    | .more => run d wire n u
    | _ => none

private theorem Trace.eval {d wire target ord value s l out} {endPC : Nat}
    (path : Trace d wire target ord value s l ⟨endPC,endPC,[]⟩ out) {c : Step.State μ}
    (rep : Rep target ord c s l) (valid : Scan.Valid wire.length s) (size : wire.length ≤ 4000000)
    (fuel : Nat) (enough : (ReleaseScan.grammar d false).run wire fuel s = some .complete) :
    ∃ u, run d wire fuel c = some u ∧ Rep target ord u ⟨endPC,endPC,[]⟩ out ∧ u.payload = c.payload := by
  generalize final : (⟨endPC,endPC,[]⟩ : Scan.State) = endState at path
  induction path generalizing c fuel with
  | done =>
    cases final
    have donePC : c.pos = c.limit := UInt64.toNat_inj.mp (rep.reader.pos.trans rep.reader.limit.symm)
    have empty : c.depth = 0 := UInt32.toNat_inj.mp rep.reader.depth
    cases fuel with
    | zero => cases enough
    | succ n => exact ⟨c,by simp [run,step,Step.call_complete _ _ _ donePC empty],rep,rfl⟩
  | @more ss ll mid last out move safe rest ih =>
    cases fuel with
    | zero => cases enough
    | succ n =>
      have concrete : ∃ u, step d wire c = some (.more,u) ∧ u.payload = c.payload ∧
          Rep target ord u mid (observe d wire target.toNat (fun i => (value i).toNat) ss ll) := by
        by_cases end_ : c.pos = c.limit
        · exact step_end d rep valid end_ move value safe
        · exact step_inside d rep valid size end_ move (fun i => (value i).toNat)
      obtain ⟨u,ran,keep,state⟩ := concrete
      rw [Scan.Grammar.run,move] at enough
      obtain ⟨v,finish,r,val⟩ := ih state ((ReleaseScan.grammar d false).valid_next valid move) n enough final
      exact ⟨v,by simp [run,ran,finish],r,val.trans keep⟩

def start (wire : Bytes) (scratch : Driver.Scratch) (off : UInt32) (c : Step.State μ) : Step.State μ :=
  {ScanEngine.start wire scratch c.payload with
    inLoop := c.inLoop
    ordinal := c.ordinal
    layout := ⟨off,fun _ => some 0,fun _ => some 0,c.slots.ordinals,0,0⟩}

def query (d : Directory) (scratch : Driver.Scratch) (c : Step.State μ) : Option Nat := do
  let u ← run d d.main (74*d.main.length+2) (start d.main scratch c.pos.toUInt32 c)
  return u.layout.result.toNat

private def valueAt (c : Step.State μ) (i : Nat) : UInt8 :=
  if h : i < 4 then (c.slots.ordinals ⟨i,h⟩).getD 0 else 0

private theorem rootBorrow {c : Step.State μ} {ords : List Nat}
    (active : ReleaseExecHeader.activeOrds [] c = some ords) (length : ords.length = c.loops.toNat)
    (small : c.loops.toNat ≤ 4) : Borrow c.slots.ordinals (valueAt c) 0 ords.reverse := by
  have live (i n : Nat) (at_ : ords.reverse[i]? = some n) :
      ∃ (j : Fin 4) (v : UInt8), j.val = i ∧ c.slots.ordinals j = some v ∧ v.toNat = n := by
    have indices : i < ords.reverse.length := (List.getElem?_eq_some_iff.mp at_).choose
    have below : i < c.loops.toNat := by simpa [length] using indices
    let j : Fin 4 := ⟨i,by omega⟩
    obtain ⟨v,slot,eq⟩ := ReleaseExecHeader.activeOrds_main_slot active j below
    exact ⟨j,v,rfl,slot,Option.some.inj (eq.symm.trans at_)⟩
  constructor
  · intro i n at_
    obtain ⟨j,v,addr,slot,rfl⟩ := live i n at_
    subst i
    simp [valueAt,slot]
  · intro i n j at_ addr
    obtain ⟨k,v,ix,slot,_⟩ := live i n at_
    have same : j = k := Fin.ext (by omega)
    subst j
    simp [valueAt,slot]

/-- Evaluate the actual layout rescan from a reachable main header and
arbitrary scratch. Both its borrowed ordinals and its checked uint64
result agree with the declared SIGSITE query. -/
theorem query_eq (d : Directory) (scratch : Driver.Scratch) (c : Step.State μ)
    (code : List Instr) (parsed : scan d false d.main = .code code)
    (size : d.main.length ≤ 4000000) (ords : List Nat)
    (active : ReleaseExecHeader.activeOrds [] c = some ords) (length : ords.length = c.loops.toNat)
    (small : c.loops.toNat ≤ 4) (hit : Focus c.pos.toNat ords.reverse code) :
    query d scratch c = siteAt d ords c.pos.toNat := by
  let shape := mainShape d parsed
  have pc := shape.focus_inside hit
  have off : c.pos.toUInt32.toNat = c.pos.toNat := by
    rw [UInt64.toNat_toUInt32,Nat.mod_eq_of_lt (by omega)]
  let pos := c.pos.toUInt32
  let z := start d.main scratch pos c
  let fs : List Scan.Saved := []
  let vals := valueAt c
  obtain ⟨after,path,tracked⟩ := rangeTrace shape d.main pos c.slots.ordinals vals d.main.length fs
    (Nat.zero_le _) (Nat.le_refl _) (by simp [rangeBytes]) rfl rfl ords.reverse
    (rootBorrow active length small) (.inr (off ▸ hit)) ⟨0,0⟩ []
  have init : Rep pos c.slots.ordinals z (Scan.initial d.main) ⟨Layout.wordCounts ⟨0,0⟩,[]⟩ :=
    ⟨ScanStack.Rep.start _ _ rfl (UInt64.toNat_ofNat_of_lt' (by change d.main.length < 2^64; omega)) rfl rfl,
      rfl,rfl,rfl,rfl,.nil⟩
  have prog := (ReleaseScan.grammar d false).classify_part d.main
  have tag := ReleaseScan.root_part d false d.main
  rw [parsed] at tag
  have complete : (ReleaseScan.grammar d false).part 0 0 d.main = .complete := by
    cases stat : (ReleaseScan.grammar d false).part 0 0 d.main <;> simp [stat,ReleaseRange.observed] at tag ⊢ <;> cases tag
  rw [complete] at prog
  obtain ⟨u,ran,state,_⟩ := path.eval init (Scan.valid_initial d.main) size _ prog
  obtain ⟨idx,idxEq⟩ := hit.selected
  have measured := tracked.found idx (by simpa [pos,off] using idxEq)
  have selected : after.selected = idx := by simpa using measured.2.2
  have allByte : ∀ i ∈ ords.reverse, i < 256 := by
    intro i member
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp member
    have known := (rootBorrow active length small).values j i hj
    have bound := (vals j).toNat_lt
    simp only [Nat.zero_add] at known
    change (vals j).toNat = i at known
    omega
  have asBytes : (ords.reverse.map Nat.toUInt8).map UInt8.toNat = ords.reverse := by
    rw [List.map_map]
    calc
      _ = ords.reverse.map id := List.map_congr_left (fun a ha => by
        simp [Nat.mod_eq_of_lt (allByte _ ha)])
      _ = _ := List.map_id _
  let raw := VM.codeLayout c.pos.toNat ords.reverse (layoutCode code)
  have rr := range_eq d c.pos.toNat d.main.length 0 ⟨0,0⟩ d.main [] code ords.reverse ⟨0,none⟩ parsed
  simp only [List.reverse_nil, layoutCode, VM.codeLayout, Walker.empty_append] at rr
  have bounds := uint64_exact d c.pos.toNat (ords.reverse.map Nat.toUInt8) raw size (by rwa [asBytes])
  have exactIdx := bounds.2 idx idxEq
  have queryOut : query d scratch c = some idx := by
    change (run d d.main _ z).bind _ = _
    rw [ran]
    simp [state.result,Layout.wordCounts,selected,Nat.mod_eq_of_lt exactIdx]
  rw [queryOut,siteAt_eq d code parsed]
  exact idxEq.symm

end RegScript.CSource.ReleaseLayout
