import Lean.Util.CollectAxioms
import RegScript.ScheduledTransactionRepack
import RegScript.ScheduledPool
import RegScript.ExecutionExamples
import RegScript.ScheduleFootprint
import RegScript.ScheduledExamples

/-! Check the release statements at each boundary, including properties
that are stronger than equality of the two public observations. -/
open Lean RegScript

run_cmd do
  for name in [``ReleaseTransport.tapscript_raw, ``ReleaseTransport.resolve_iff,
      ``ReleaseTransport.authenticate_valid, ``ReleaseTransport.schedule_bounds,
      ``ZstdTransport.native_eq, ``Zstd.PageRead.program_span, ``ExecutionReads.span_append,
      ``ExecutionReads.activeBody_projects,
      ``ExecutionReads.activeRun_success, ``ExecutionReads.activeUnrestricted,
      ``ExecutionReads.activeTrace_exists, ``ExecutionReads.ActiveTrace.accepted,
      ``ExecutionReads.ActiveTrace.physical, ``ExecutionReads.ActiveTrace.feasible_iff,
      ``ExecutionReads.ActiveTrace.replacement_iff, ``Scheduled.repack,
      ``UniversalSchedule.solve_spec, ``UniversalSchedule.schedule_spec,
      ``UniversalSchedule.bounds_of_observations, ``UniversalSchedule.assess_none_iff,
      ``UniversalSchedule.assess_spec, ``UniversalSchedule.assess_complete,
      ``UniversalSchedule.no_iff_finite, ``GoodSchedule.preserves_iff, ``GoodSchedule.replacement_iff,
      ``GoodSchedule.feasible_iff, ``GoodSchedule.shorter_iff, ``GoodSchedule.of_family,
      ``GoodSchedule.finite_obstruction, ``GoodSchedule.transport_iff_of_individual,
      ``Zstd.Native.lastUse_p2, ``Zstd.Native.lastUse_local,
      ``ReadWindow.within_iff, ``ReadWindow.forward_main, ``ReadWindow.main_chunks,
      ``GoodSchedule.automatic_p2, ``GoodSchedule.automatic_sixty,
      ``GoodSchedule.automatic_local, ``GoodSchedule.obstruction,
      ``GoodSchedule.shared_of_lifetimes, ``GoodSchedule.deadlines,
      ``GoodSchedule.routine_tail, ``GoodSchedule.stride, ``GoodSchedule.automatic_sparse,
      ``ScheduleFootprint.Layout.trace, ``ScheduleFootprint.Layout.shared,
      ``GoodSchedule.resident, ``Scheduled.transaction_repack, ``Scheduled.resident,
      ``Scheduled.active_resident, ``Scheduled.active_accounted,
      ``Scheduled.presentedPaths_register, ``Scheduled.presentedPaths_other,
      ``Scheduled.activeTransaction_iff, ``Scheduled.active_conservation,
      ``Compute.accepted_block_ticks, ``Compute.effective_weight, ``Compute.funding,
      ``CSource.Reserve.admitted_cost, ``ReleasePool.register_at,
      ``Scheduled.sourceTransaction_eq, ``Scheduled.transaction_iff, ``Scheduled.conservation] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
