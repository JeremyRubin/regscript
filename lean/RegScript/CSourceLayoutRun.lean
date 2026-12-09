import RegScript.CSourceLayoutClose

namespace RegScript.CSource.LayoutPass
open Driver Step Native

def run (wire : Bytes) : Nat → Step.State μ → Option UInt64
  | 0, _ => none
  | n+1, c => do
    let (tag, t) ← step wire c
    match tag with
    | .more => run wire n t
    | .complete => return t.layout.result
    | _ => none

private theorem complete_only {wire : Bytes} {s : Scan.State} {tag : Wire.PreflightResult}
    (done : Scan.step wire s = .inl tag) (inside : s.pc ≠ s.limit) : tag ≠ .complete := by
  intro eq
  subst tag
  rw [Scan.step, if_neg inside] at done
  split at done <;> try cases done
  split at done <;> try cases done
  all_goals split at done <;> cases done

local instance : NatCast UInt64 := ⟨UInt64.ofNat⟩

theorem run_eq {wire : Bytes} {target : UInt32} {ord : Fin 4 → Option UInt8}
    (value : Nat → UInt8) (known : OrdinalsOK wire target ord value) (size : wire.length ≤ 4000000)
    (n : Nat) {c : Step.State μ} {s : Scan.State} {log : Layout.Log UInt64}
    (rep : Rep wire target ord c s log) (safe : Scan.Valid wire.length s) :
    run wire n c = (Layout.run wire target.toNat (fun i => (value i).toNat) n s log).map (·.selected) := by
  induction n generalizing c s log with
  | zero => rfl
  | succ n ih =>
    rw [Layout.run]
    cases call : Scan.step wire s with
    | inr t =>
      have out : ∃ u, step wire c = some (.more,u) ∧ u.payload = c.payload ∧
          Rep wire target ord u t (Layout.observe wire target.toNat (fun i => (value i).toNat) s log) := by
        by_cases atEnd : c.pos = c.limit
        · exact step_end rep safe atEnd call value known
        · exact step_inside rep safe size atEnd call _
      obtain ⟨u, got, _, related⟩ := out
      simpa [run, got] using ih related (safe.next call)
    | inl tag =>
      by_cases atEnd : c.pos = c.limit
      · have pos : s.pc = s.limit := rep.reader.pos.symm.trans ((congrArg UInt64.toNat atEnd).trans rep.reader.limit)
        rw [Scan.step, if_pos pos] at call
        cases frames : s.frames with
        | nil =>
          rw [frames] at call
          cases call
          have empty : c.depth = 0 := UInt32.toNat_inj.mp (rep.reader.depth.trans (frames ▸ rfl))
          simp [run,step,Step.call_complete _ _ _ atEnd empty,rep.result]
        | cons f fs =>
          simp only [frames] at call
          split at call <;> contradiction
      · have interior : s.pc ≠ s.limit := by
          intro eq; exact atEnd (UInt64.toNat_inj.mp (rep.reader.pos.trans (eq.trans rep.reader.limit.symm)))
        have reject := complete_only call interior
        have base := ScanPass.step_inside rep.reader safe size atEnd
        unfold ScanPass.Agrees at base
        rw [call] at base
        obtain ⟨u,raw,_⟩ := base
        rw [ScanPass.step, Step.call_header _ _ _ atEnd] at raw
        change ((ScanPass.header wire ⟨true,false⟩ c).map _) = some (scanTag tag,u) at raw
        have act := Step.call_header ⟨true,true⟩ (withSourceRepeat (header wire)) c atEnd
        change step wire c = ((header wire ⟨true,true⟩ c).map _) at act
        rw [header] at act
        have same : ScanPass.header wire ⟨true,true⟩ c = ScanPass.header wire ⟨true,false⟩ c := rfl
        rw [same] at act
        cases src : ScanPass.header wire ⟨true,false⟩ c with
        | none => simp [src] at raw
        | some data =>
          obtain ⟨tag',out⟩ := data
          cases tag <;> cases tag' <;> simp_all [scanTag,run]

/-- The omitted members of the local C layout initializer are zero. Its
ordinal pointer borrows the executing walker, and its frame scratch is
independent of that walker. -/
def query (wire : Bytes) (scratch : Scratch) (offset : UInt32) (ord : Fin 4 → Option UInt8)
    (inLoop : Bool) (ordinal : UInt8) : Option UInt64 :=
  let c := {ScanPass.start wire scratch () with
    inLoop, ordinal, layout := ⟨offset,fun _ => some 0,fun _ => some 0,ord,0,0⟩}
  run wire (74 * wire.length + 2) c

theorem query_eq (wire : Bytes) (scratch : Scratch) (offset : UInt32) (ord : Fin 4 → Option UInt8)
    (inLoop : Bool) (ordinal : UInt8) (value : Nat → UInt8)
    (known : OrdinalsOK wire offset ord value) (size : wire.length ≤ 4000000) :
    query wire scratch offset ord inLoop ordinal = (Layout.runWord wire offset.toNat value).map (·.selected) := by
  unfold query Layout.runWord
  refine run_eq value known size _ ?_ (Scan.valid_initial wire)
  exact ⟨ScanStack.Rep.start _ _ rfl (UInt64.toNat_ofNat_of_lt' (by change wire.length < 2^64; omega))
    rfl rfl, rfl, rfl, rfl, rfl, .nil, .start ..⟩

theorem query_execution (wire : Bytes) (scratch : Scratch) {c : Step.State μ} {s : Native.Execute.State}
    (rep : ExecuteControl.Rep c s) (wins : Native.Execute.Windows wire s)
    (inside : s.pc < s.limit) (size : wire.length ≤ 4000000) :
    query wire scratch c.pos.toUInt32 c.slots.ordinals c.inLoop c.ordinal =
      (Layout.runWord wire s.pc (fun i => (s.ordinals.map Nat.toUInt8).reverse[i]?.getD 0)).map (·.selected) := by
  have bound := wins.current.bounds
  have pos : c.pos.toUInt32.toNat = s.pc := by
    rw [UInt64.toNat_toUInt32, ← rep.fields.1, Nat.mod_eq_of_lt (by omega)]
  rw [query_eq _ _ _ _ _ _ (fun i => (s.ordinals.map Nat.toUInt8).reverse[i]?.getD 0) _ size,pos]
  intro j lo hi body hit
  rw [pos] at hit
  obtain ⟨v, atSlot, eq⟩ := ExecuteControl.ordinal_for_body rep wins inside j body hit
  exact atSlot.trans (congrArg some eq.symm)

end RegScript.CSource.LayoutPass
