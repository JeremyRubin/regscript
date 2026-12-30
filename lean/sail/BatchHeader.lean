import BatchDirectory

/-! The packed release decoder and the linked scanner agree at
the scan call site for every header handled by rs_batch_visit. -/
namespace RegScript.RV64.SailProof.Batch

open BatchId ReleaseControl

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- At the scan call site the header is already consumed. RESTORE
only needs the call-depth field when scanning outside a definition. -/
def HeaderScan (text : List Nat) (l : Site) : Prop :=
  ∀ {s : Cpu} {domain : Nat → Prop} {v : Registers} {m : RAM}
    {pc d p table start loops : Nat} {memory : Bytes} {r : CSource.Reader}
    {dir : ReleaseControl.Directory} {current : Option Nat} {header : UInt8},
    Ready s v (ptr (l.start-36)) → Covers s m domain → Batch.Call domain v m d pc →
    r.Live memory (2^64-1) → Operands domain v d p r.len m (r.unread memory) →
    v 12 = header.toNat → v 13 = 1 → v 14 = 0 →
    (header = 0x5c ∨ header = 0x5d ∨ header = 0x5e) →
    (header = 0x5e → GuardReads domain v m d ∧ (current = none → callCount m d = 0)) →
    Loaded domain v m d p table start dir current → Bindings domain v d dir.cursorBanks.length m →
    let frame := ReleaseControl.frame dir current loops header (r.unread memory)
    ScanReturn text domain s v pc p r.len (frameStatus frame) (frameTail frame) m

variable {text : List Nat} {l : Site} {reader take : Nat}

theorem FromEntry.headers (run : FromEntry text l) (code : ScanCode text l reader take)
    (guard : Guard (loadLinked text 0) l) : HeaderScan text l := by
  intro s domain v m pc d p table start loops memory r dir current header
    entry ram h live data hdr scan fresh kind restore loaded bindings
  rcases kind with rfl | rfl | rfl
  · change v 12 = 0x5c at hdr
    have first : First domain v m d pc := ⟨h, .inl hdr, fun eq => by omega⟩
    change ScanReturn text domain s v pc p r.len
      (frameStatus (directFrame dir current false (r.unread memory)))
      (frameTail (directFrame dir current false (r.unread memory))) m
    have report := loaded.direct_status false (r.unread memory) rfl
    rw [report.1, report.2]
    exact run.single code entry ram first live data (by omega) scan fresh loaded.asTable bindings
  · change v 12 = 0x5d at hdr
    change ScanReturn text domain s v pc p r.len
      (frameStatus (batchFrame dir current (r.unread memory)))
      (frameTail (batchFrame dir current (r.unread memory))) m
    have report := batch_status dir current (r.unread memory)
    rw [report.1, report.2]
    match parsed : ReleaseBatch.read (arities dir) dir.cursorBanks
        (callMarker dir current) (r.unread memory) with
    | none | some .marker =>
      have done := run.total code (banks := dir.cursorBanks) entry ram h live data
        hdr scan fresh loaded.asTable bindings
      rw [parsed] at done
      exact done.stop p r.len
    | some (.parsed batch rest) =>
      obtain ⟨u, out, abi, status, hit, suffix, outside⟩ :=
        run.batch code entry ram h live data hdr scan fresh loaded.asTable bindings parsed
      refine ⟨_, u, out, abi, status, hit, outside, ?_⟩
      intro tail eq
      cases eq
      exact suffix.reader
  · change v 12 = 0x5e at hdr
    obtain ⟨fields, depth⟩ := restore rfl
    change ScanReturn text domain s v pc p r.len
      (frameStatus (directFrame dir current true (r.unread memory)))
      (frameTail (directFrame dir current true (r.unread memory))) m
    by_cases main : current = none
    · have ok : allowed v m d := ⟨loaded.defining.mpr main, depth main⟩
      have first : First domain v m d pc := ⟨h, .inr (.inr hdr), fun _ => ⟨fields, ok⟩⟩
      have report := loaded.direct_status true (r.unread memory) (by rw [main]; rfl)
      rw [report.1, report.2]
      exact run.single code entry ram first live data (by omega) scan fresh loaded.asTable bindings
    have bad : ¬ allowed v m d := fun ok => main (loaded.defining.mp ok.1)
    obtain ⟨u, abi, status, hit⟩ := guard.reject code.byte.toImage code.args.ids code.args.pop
      entry ram h hdr fields bad
    have rejected : directFrame dir current true (r.unread memory) = none := by
      cases current with
      | none => contradiction
      | some _ => rfl
    rw [rejected]
    exact ⟨42, u, saved v m, abi, status, hit, (fun i away _ => saved_outside _ _ _ away h.room),
      fun _ eq => nomatch eq⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Batch
