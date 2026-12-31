import WalkExecAllVisits

/-! A completed scan reduces the entire execution to local handler
  steps. Both IF arms have checked geometry. Only the selected arm runs.
  Ordinals, offsets and dispatches come from the release definitions. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

variable {svc : Link.Services} {m : Model} {k : Scope} {pos fuel : Nat} {d : Depth} {wire : Bytes}
  {rev code : List ReleaseControl.Instr} {st : State} {s : Cpu}

theorem Steps.range (rules : Steps svc m)
    (scan : scanRange m.dir m.definition fuel pos d wire rev Extensions.reader = .code code)
    (level : k.depth = d) (live : m.live k pos wire st s) :
    ServiceRun svc m s (ReleaseReplay.range m.dir m.definition m.effects m.invoke fuel pos d wire
      k.ids k.ifs st Extensions.reader) (m.live k (pos+wire.length) []) := by
  induction fuel generalizing pos d wire rev code k st s with
  | zero =>
    cases wire with
    | nil => exact .done live
    | cons => cases scan
  | succ fuel ih =>
    cases wire with
    | nil => exact .done live
    | cons b tail =>
      simp only [scanRange] at scan
      cases read : Extensions.reader m.dir m.definition d.loops b tail with
      | none => rw [read] at scan; cases scan
      | some f =>
        rw [read] at scan
        have parts := Extensions.reader_parts _ _ _ _ _ _ read
        cases f with
        | special atom rest =>
          change tail = tail.take (tail.length-rest.length) ++ rest at parts
          have len := congrArg List.length parts
          rw [List.length_append] at len
          rw [specialRange read,
            show pos+(b::tail).length = pos+1+tail.length-rest.length+rest.length by
              rw [List.length_cons]; omega]
          apply (rules.special read live).bind
          intro u t ready
          exact ih scan level ready
        | ordinary f =>
          cases f with
          | success => cases scan
          | op args rest =>
            change tail = args ++ rest at parts
            have len := congrArg List.length parts
            rw [List.length_append] at len
            rw [ordinaryRange read,
              show pos+(b::tail).length = pos+1+args.length+rest.length by
                rw [List.length_cons]; omega]
            apply (rules.ordinary read live).bind
            intro u t ready
            exact ih scan level ready
          | loop last body rest =>
            obtain ⟨pre, size, eq⟩ := parts
            have len : tail.length = 2+body.length+rest.length := by
              rw [eq, List.length_append, List.length_append, size, Nat.add_assoc]
            dsimp only at scan
            split at scan
            · cases scan
            rename_i room
            cases inner : scanRange m.dir m.definition fuel (pos+3)
                {d with loops := d.loops+1} body [] Extensions.reader with
            | invalid | success => rw [inner] at scan; cases scan
            | code bodyCode =>
              rw [inner] at scan
              rw [loopRange read, show pos+(b::tail).length = pos+3+body.length+rest.length by
                rw [List.length_cons]; omega]
              apply (rules.loop (by rw [level]; exact Nat.lt_of_not_ge room) read live).bind
              intro u t entered
              have visits := rules.fold (step := fun v i =>
                  ReleaseReplay.range m.dir m.definition m.effects m.invoke fuel (pos+3)
                    {d with loops := d.loops+1} body (i::k.ids) k.ifs v Extensions.reader)
                (fun _ ready => ih inner (by simp [Scope.depth, level]) ready) entered
              apply visits.bind
              intro v cpu ready
              exact ih scan level ready
          | branch cond n yes no rest =>
            obtain ⟨pre, size, eq⟩ := parts
            have len : 1+tail.length = n+yes.length+no.length+rest.length := by
              rw [eq, List.length_append, List.length_append, List.length_append]
              omega
            dsimp only at scan
            split at scan
            · cases scan
            rename_i room
            let deeper := {d with branches := d.branches+1}
            cases left : scanRange m.dir m.definition fuel (pos+n) deeper yes [] Extensions.reader with
            | invalid | success => rw [left] at scan; cases scan
            | code a =>
              rw [left] at scan
              cases right : scanRange m.dir m.definition fuel (pos+n+yes.length) deeper no [] Extensions.reader with
              | invalid | success => rw [right] at scan; cases scan
              | code z =>
                rw [right] at scan
                let stop := pos+n+yes.length+no.length
                rw [branchRange read, show pos+(b::tail).length = stop+rest.length by
                  unfold stop; rw [List.length_cons]; omega]
                apply (rules.branch (by rw [level]; exact Nat.lt_of_not_ge room) read live).bind
                rintro ⟨truth, u⟩ t entered
                have resume {i v cpu} (le : i ≤ stop)
                    (done : m.live (k.arm stop rest) i [] v cpu) :
                    ServiceRun svc m cpu (ReleaseReplay.range m.dir m.definition m.effects m.invoke fuel
                      stop d rest k.ids k.ifs v Extensions.reader) (m.live k (stop+rest.length) []) := by
                  apply Link.ThroughServices.bind (rules.join le done)
                  intro back ready
                  exact ih scan (k := k) (st := v) level ready
                cases truth with
                | false =>
                  have arm := ih right (k := k.arm stop rest) (st := u) (s := t)
                    (by simp [Scope.depth, deeper, level]) entered
                  apply arm.bind
                  intro v cpu done
                  exact resume (Nat.le_refl _) done
                | true =>
                  have arm := ih left (k := k.arm stop rest) (st := u) (s := t)
                    (by simp [Scope.depth, deeper, level]) entered
                  apply arm.bind
                  intro v cpu done
                  exact resume (Nat.le_add_right _ _) done

/-- The same local obligations apply at arbitrary routine entries.
    The directory, enclosing ordinals and incoming state are parameters. -/
theorem Steps.scanned (rules : Steps svc m)
    (scan : scanRange m.dir m.definition wire.length 0 d wire [] Extensions.reader = .code code)
    (level : k.depth = d) (live : m.live k 0 wire st s) :
    ServiceRun svc m s (execList m.effects m.invoke k.ids k.ifs st code) (m.live k wire.length []) := by
  rw [ReleaseReplay.range_eq _ _ _ _ wire.length 0 d wire [] code scan]
  simp only [List.reverse_nil, execList, Option.bind_some]
  have run := rules.range (fuel := wire.length) (rev := []) (d := d) (code := code) scan level live
  rwa [Nat.zero_add] at run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
