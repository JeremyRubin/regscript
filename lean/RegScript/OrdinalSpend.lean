import RegScript.OrdinalExample
import RegScript.HostLeaf

namespace RegScript.Examples
open VM Proof Wire

/-- Read and check the one-byte ordinal on each visit to the loop. -/
def ordinalProgram (lastOrdinal : UInt8) : Bytes := [0x50, lastOrdinal, 4, 0, 1, 0xc0, 0x30]

private def ordinalBody : List Instr := [.op 3 0 [1], .op 5 0xc0 [0x30]]

private theorem scan_ordinalProgram (lastOrdinal : UInt8) :
    scan (ordinalProgram lastOrdinal) = .program [.loop lastOrdinal 4 ordinalBody] := rfl

private theorem visit_iff (ctx : Context) (frame : ExecFrame) (i : Nat)
    (post : Machine → Prop) (st : Machine) :
    codeVC ctx (frame.enter i) False ordinalBody post st ↔
      match st.stream with
      | [] => False
      | b :: tail => b = UInt8.ofNat i ∧ 3 ≤ st.work ∧
          post { st with
            stream := tail, work := st.work - 3
            registers := fun r => if r = 0 then [b] else st.registers r } := by
  cases wire : st.stream <;>
    simp (config := {decide := true}) [ordinalBody, codeVC, instrVC, observe_bind,
      observe_debit, observe_guarded, observe_guard, observe.eq_2, base, Machine.read,
      Machine.write, Machine.source, wire, units, Nat.sub_sub] <;> grind

private theorem visits_iff (ctx : Context) (frame : ExecFrame) (indices : List Nat)
    (st : Machine) (remaining : Nat) :
    indices.foldr (fun i cont => codeVC ctx (frame.enter i) False ordinalBody cont)
        (fun s => finish s = some (.normal remaining)) st ↔
      st.stream = indices.map UInt8.ofNat ∧ st.stack = [] ∧ st.alt = [] ∧
        st.work = remaining + 3 * indices.length := by
  induction indices generalizing st with
  | nil => simp [finish, and_assoc]
  | cons i rest ih =>
    simp only [List.foldr_cons, visit_iff, List.map_cons, List.length_cons]
    cases st.stream <;> simp [ih] <;> grind

/-- On every byte encoding of the last ordinal, characterize the exact witness and
debit. The last ordinal determines the final byte. -/
theorem ordinalProgram_iff (ctx : Context) (lastOrdinal : UInt8) (stream : Bytes)
    (budget remaining : Nat) :
    evalLeaf ctx (ordinalProgram lastOrdinal) stream budget = some (.normal remaining) ↔
      stream = (List.range (lastOrdinal.toNat + 1)).map UInt8.ofNat ∧
        budget = remaining + (2 + 3 * (lastOrdinal.toNat + 1)) := by
  refine (leafVC_iff ctx _ stream budget (· = some (.normal remaining))).symm.trans ?_
  rw [leafVC, scan_ordinalProgram]

  simp (config := {decide := true}) [codeVC, instrVC, observe_debit, units, visits_iff] <;> grind

end RegScript.Examples

namespace RegScript.Host
open Examples

/-- Exact result of validating the ordinal loop on an authenticated
register input. The witness funds every matching stream for every
encodable last ordinal. An oversized annex can still reject. -/
theorem ordinalProgram_input (tx : Tx) (idx : UInt32) (input : Input)
    (lastOrdinal : UInt8) (stream siblings : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hd : siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 (ordinalProgram lastOrdinal))) :
    let witness := leafWitness (ordinalProgram lastOrdinal) stream siblings payload
    let size := witnessSize witness
    checkInput tx idx witness =
      if size ≤ 4000000 ∧ stream = (List.range (lastOrdinal.toNat + 1)).map UInt8.ofNat
      then some (.normal (workBudget size - (2 + 3 * (lastOrdinal.toNat + 1))))
      else none := by
  let program := ordinalProgram lastOrdinal
  let size := witnessSize (leafWitness program stream siblings payload)
  let ctx := leafContext tx input idx program payload
  change checkInput tx idx (leafWitness program stream siblings payload) = _
  rw [checkInput_eq_leaf tx idx input program stream siblings payload hi hd hc]
  change (if size ≤ 4000000 then (VM.evalLeaf ctx program stream (workBudget size))
    else none) = _
  by_cases small : size ≤ 4000000
  · rw [if_pos small]
    by_cases good : stream = (List.range (lastOrdinal.toNat + 1)).map UInt8.ofNat
    · have funded : 2 + 3 * (lastOrdinal.toNat + 1) ≤ workBudget size := by
        have span : stream.length ≤ size := by
          simp only [size, leafWitness, List.cons_append, witnessSize, List.map_cons, List.sum_cons]
          omega
        rw [good, List.length_map, List.length_range] at span
        dsimp [workBudget]
        omega
      have run := (ordinalProgram_iff ctx lastOrdinal stream (workBudget size)
        (workBudget size - (2 + 3 * (lastOrdinal.toNat + 1)))).mpr ⟨good, by omega⟩
      change VM.evalLeaf ctx program stream (workBudget size) = _ at run
      rw [run, if_pos ⟨small, good⟩]
    · rw [if_neg (fun h => good h.2)]
      have noMarker := VM.evalLeaf_ne_marker_of_program ctx stream (workBudget size)
        (scan_ordinalProgram lastOrdinal)
      cases run : VM.evalLeaf ctx program stream (workBudget size) with
      | none => rfl
      | some result =>
        cases result with
        | marker => exact False.elim (noMarker run)
        | normal rem =>
          obtain ⟨wire, _⟩ := (ordinalProgram_iff ctx lastOrdinal stream _ rem).mp run
          exact False.elim (good wire)
  · rw [if_neg small, if_neg (fun h => small h.1)]

/-- For the seven-byte loop the only accepted stream is 00 01, at an
exact cost of eight units including the loop overhead. -/
theorem ordinals_input (tx : Tx) (idx : UInt32) (input : Input)
    (stream siblings : Bytes) (payload : Option Bytes)
    (hi : tx.inputs[idx.toNat]? = some input)
    (hd : siblings.length % 32 = 0 ∧ siblings.length ≤ 4096)
    (hc : input.spent.script = [0x52,0x20] ++
      merkleRoot Hash.sha256 siblings (leafHash Hash.sha256 ordinals)) :
    let witness := leafWitness ordinals stream siblings payload
    checkInput tx idx witness =
      if witnessSize witness ≤ 4000000 ∧ stream = [0,1]
      then some (.normal (workBudget (witnessSize witness) - 8))
      else none := by
  have run := ordinalProgram_input tx idx input 1 stream siblings payload hi hd hc
  simpa [show ordinalProgram 1 = ordinals from rfl, show (1 : UInt8).toNat + 1 = 2 from rfl,
    show (List.range 2).map UInt8.ofNat = [0, 1] from rfl] using run

end RegScript.Host
