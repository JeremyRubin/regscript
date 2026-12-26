import InputReserveLaunch
import InputReserveLinked
import InputStandaloneSelect
import InputAfterAuth

/-! A failed authentication goes straight back to the caller. Otherwise
  machine setup and one fill reach the checked single-program reserve call. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Verifier

variable {domain : Nat → Prop} {s : Cpu} {m a : RAM} {r w : Registers}
  {base pc len bytes total fuel : Nat} {refs : Pointers}
  {control : List UInt8} {annex : Option (List UInt8)}
variable {t : Registers} {wire stream : Nat}

theorem directPreserved (same : Preserved (standaloneArgs r) t) : Preserved r t := by
  intro i quiet
  have free : i ≠ 6 ∧ i ≠ 15 ∧ i ≠ 14 ∧ i ≠ 16 := by
    simp [volatile] at quiet
    omega
  rw [same i quiet]
  simp only [standaloneArgs, put, free, ↓reduceIte]

theorem AuthReturn.denied
    (ret : AuthReturn domain base inputBase (standaloneArgs r) m wire false s t)
    (stack : Stack domain base (standaloneArgs r) pc m) :
    ∃ u, Preserved r u ∧ u 10 = 0 ∧ Link.AtPC text domain s 7 pc u m := by
  have next : Link.AtPC text domain s 1 (inputBase+193) t m := by
    apply verifier_image.segment (by decide) ret.ready ret.ram
    have setup : SetupCode (loadLinked text 0) inputBase := input_setup
    rw [setup.auth, if_pos (show t 10 = 0 from ret.verdict)]
    exact Link.Reaches.tail _ _ _ _
  obtain ⟨u, same, bit, hit⟩ :=
    input_debit.rejectRun input_return verifier_image next stack ret.fixed
  exact ⟨u, directPreserved same, bit, hit⟩

theorem AuthReturn.reserve
    (ret : AuthReturn domain base inputBase (standaloneArgs r) m wire true s t)
    (stack : Stack domain base (standaloneArgs r) pc m)
    (saved : SavedArgs m base w wire bytes) (pool : w 15 = 0)
    (source : WitnessItem domain m (w 12) stream len)
    (apart : w 12+16 ≤ base ∨ base+464 ≤ w 12) :
    let a := setupRAM m base (w 10) (w 11) stream len wire bytes
    let z := reserveRAM a base (w 29)
    Link.ThroughFills text domain (fun back =>
      ∃ u, Link.AtPC text domain back 31 48 u z ∧
        Fixed base (standaloneArgs r) u ∧ ReserveCall u z base inputBase (w 29) wire bytes ∧
        Stack domain base (standaloneArgs r) pc z ∧ SetupFields a base (w 10) wire len bytes) s := by
  apply input_setup.fill verifier_image ret.ready ret.ram stack ret.fixed
    (by rw [ret.verdict]; decide)
  intro back u ready ram same
  have initialized := input_setup.initialize verifier_image ready ram same stack ret.fixed ret.arg
    saved.items saved.savedLength saved.workspace saved.verifier source.mapped source.room
    (by omega) source.data source.length
  have held := ret.fixed.machine same (w 12) stream len bytes (w 10) (w 11)
  let a := setupRAM m base (w 10) (w 11) stream len wire bytes
  have kept : SetupWrites base a m := setupRAM.keep
  have live := stack.keep (a := a) fun k lo _ => kept k (by omega)
  have count : readLE a 8 base = w 29 :=
    (read_same _ _ fun k lo hi => kept k (by omega)).trans saved.physical
  obtain ⟨v, hit, fixed, args⟩ := input_reserve.launch input_setup verifier_image initialized
    live held (((kept.read 8 40 (by decide)).trans saved.pool).trans pool) count
    ((kept.read 8 432 (by decide)).trans saved.program)
    ((kept.read 8 440 (by decide)).trans saved.length)
  have fits : len < 2^64 := source.length ▸ read_fits m 8 _
  exact .done ⟨v, hit, fixed, args, live.keep (fun k lo _ => reserveRAM.keep (by omega)),
    setupRAM.fields saved.workspace saved.program fits saved.savedLength⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
