import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import RegScript.BankMoves
import RegScript.CSource.Public.Resident
import RegScript.CSource.Public.Defined
import RegScript.CSource.Fault.Link
import RegScript.CSource.Fault.Inventory
import RegScript.CSource.Fault.Execute
import RegScript.CSource.Fault.Library
import RegScript.CSource.Fault.Primitives
import RegScript.CSource.Fault.Readers
import RegScript.CSource.Fault.Values
import RegScript.CSource.Fault.ControlTrace
import RegScript.CSource.Fault.ControlCoverage
import RegScript.CSource.Fault.Integer
import RegScript.CSource.Fault.Evaluate
import RegScript.CSource.Fault.Memory
import RegScript.CSource.Fault.Code
import RegScript.CSource.Memory.Match
import RegScript.CSource.Public.Placement
import RegScript.CSource.Clang.LiteralPointer
import RegScript.CSource.Public.Relocation
import RegScript.CSource.Walk.Comparisons
import RegScript.CSource.Memory.Placement
import RegScript.CSource.Physical.BankRelocation
import RegScript.CSource.Walk.Relocation
import RegScript.CSource.Walk.ReaderBounds
import RegScript.CSource.Memory.Defined
import RegScript.CSource.Clang.Access
import RegScript.CSource.Physical.Transfer
import RegScript.CSource.Workspace.Registers
import RegScript.CSource.Frame.Admission
import RegScript.CSource.Bank.Age
import RegScript.CSource.Bank.Framing
import RegScript.CSource.Bank.Backing
import RegScript.CSource.Header.Stack
import RegScript.CSource.Memory.Consumption
import RegScript.CSource.Memory.SegmentSize
import RegScript.CSource.Memory.UlebCursor
import RegScript.ReleaseCalls
import RegScript.CSource.Batch.Footprint
import RegScript.CSource.Physical.Cursor
import RegScript.CSource.Batch.Shared
import RegScript.CSource.Policy.Work
import RegScript.CSource.Policy.Agreement
import RegScript.CSource.Value.Agreement
import RegScript.CSource.Hash.Agreement
import RegScript.Verifier.Parsing
import RegScript.Verifier.Reduction

namespace RegScript.CSource.Public
open PooledEntry
open ReleasePublic RestrictedC.Verifier.Walk

/-- Interpret the imported wrappers and the declared path of verify_input.
Run the imported single-input reservation and header reader. The debit
and deque calls use their release models. The host supplies authentication
and finalization replies. -/
theorem imported_pooled (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (host : ReleaseMachine.Host) (auth : Auth) (finish : Bool) (items : List Bytes)
    (physical : Nat) (ticks : Option UInt32) (out : Option Receipt) :
    let result := ReleasePublic.pooled ReleaseInterpreter.run host auth finish items physical ticks
    (run .pooled pooledCode.val ⟨items.length,physical⟩ ticks out).answer
        (verifyInput inputCode.val (ReleaseVerifier.body env host) auth finish items) =
      some ⟨result.ok, ticks.map (fun _ => result.balance), written out result.result, ticks.isNone⟩ := by
  rw [pooled_code, input_code, pooled_entry, ← ReleaseVerifier.pooled_eq env available]
  rfl

theorem imported_standalone (env : ReleaseVerifier.Environment) (available : env.workspace.available)
    (host : ReleaseMachine.Host) (auth : Auth) (finish : Bool) (items : List Bytes)
    (out : Option Receipt) :
    let result := standalone budget ReleaseInterpreter.run host auth finish items
    (run .standalone standaloneCode.val ⟨items.length,0⟩ none out).answer
        (verifyInput inputCode.val (ReleaseVerifier.body env host) auth finish items) =
      some ⟨result.2, none, written out result.1, false⟩ := by
  rw [standalone_code, input_code, standalone_entry _ _ _ _ _, ← ReleaseVerifier.standalone_eq env available]
  rfl

open Lean in
run_cmd do
  for name in [``input_code, ``standalone_code, ``pooled_code,
      ``Walk.ProgramReader.Placement.relocate_byte, ``Walk.ProgramReader.Placement.relocate_position,
      ``Walk.ProgramReader.Placement.relocate_range, ``Walk.ProgramReader.Placement.relocate_resume,
      ``Physical.view_relocated, ``Physical.peek_relocated, ``Physical.value_relocated,
      ``Physical.store_relocated, ``Physical.push_relocated, ``Physical.replace_relocated,
      ``CellWrite.Placement.add, ``CellWrite.Placement.adjacent, ``CellWrite.Represents.exists_image,
      ``CellWrite.Represents.read, ``CellWrite.Represents.move_outside, ``CellWrite.Represents.write_cell,
      ``Clang.Access.pointer_sites,
      ``Walk.ProgramReader.Placement.routine_span, ``Walk.ProgramReader.Placement.marker_eq,
      ``Walk.ProgramReader.Placement.alias_first, ``Walk.ProgramReader.Placement.alias_eq,
      ``SameSupply.available, ``SameSupply.report, ``pooled_relocated, ``standalone_relocated,
      ``Clang.LiteralPointer.check_eq, ``Clang.LiteralPointer.load_eq,
      ``pooled_placed, ``standalone_placed,
      ``ZstdCopy.match_addresses, ``ZstdCopy.match_relocated,
      ``Fault.lossless, ``Fault.injective,
      ``Fault.Memory.range_iff, ``Fault.Memory.offset_iff, ``Fault.Memory.offset_valid,
      ``Fault.Memory.difference_iff, ``Fault.Memory.load_iff, ``Fault.Memory.store_load,
      ``Fault.Memory.memmove_iff, ``Fault.Memory.memcpy_iff, ``Fault.Memory.memset_iff,
      ``Fault.Memory.memcmp_iff, ``Fault.Memory.memmove_bytes, ``Fault.Memory.freed_invalid,
      ``Fault.Memory.uninitialized_load, ``Fault.Memory.readonly_store, ``Fault.Memory.load_cell,
      ``Fault.Steps.complete,
      ``Fault.Integer.Format.convert_fits, ``Fault.Integer.arithmetic_iff, ``Fault.Integer.division_iff,
      ``Fault.Integer.shift_iff, ``Fault.Integer.update_eq, ``Fault.Integer.clz_iff, ``Fault.Integer.clz_range,
      ``Fault.Control.release, ``Fault.Control.eval_failure,
      ``Fault.Control.initializer_failure, ``Fault.Control.block_failure,
      ``Fault.Control.trace_run,
      ``Fault.ABI.load_checked, ``Fault.ABI.store_checked, ``Fault.ABI.field_bounds,
      ``Fault.Readers.resident, ``Fault.Readers.covered,
      ``Fault.Readers.exhausted_body, ``Fault.Readers.failure,
      ``Fault.Objects.read_checked, ``Fault.Objects.change_checked,
      ``Fault.Library.memcpy_iff, ``Fault.Library.memmove_iff, ``Fault.Library.memset_iff,
      ``Fault.Library.memcmp_iff, ``Fault.Library.free_iff, ``Fault.Library.clz_iff,
      ``Fault.Library.calloc_overflow, ``Fault.Library.calloc_zeroed, ``Fault.Library.null_zero,
      ``Fault.Runtime.direct, ``Fault.Runtime.covered,
      ``Fault.Inventory.release,
      ``Fault.Release.unique, ``Fault.Release.imported, ``Fault.Release.named,
      ``Clang.Access.release, ``Clang.Access.ignored_initializer,
      ``Clang.Access.literal_deref, ``Clang.Access.null_deref, ``CellWrite.ignored_load,
      ``Reader.load_defined, ``Reader.take_defined, ``PolicyRead.compact_defined,
      ``Walk.ProgramReader.range_live, ``Walk.ProgramReader.resume_position,
      ``ResidentRegisters.register_defined, ``Physical.push_defined,
      ``Physical.pushRegister_defined, ``Physical.replaceRegister_defined,
      ``StrictEntry.unique, ``pooled_defined, ``standalone_defined,
      ``round_trip, ``standalone_source, ``pooled_source, ``missing_source,
      ``driver_round_trip, ``Witness.round_trip, ``Witness.start_eq, ``Witness.Check.run_eq,
      ``DequeHeader.round_trip, ``DequeHeader.read_eq, ``DequeHeader.bind_eq, ``DequeControl.round_trip,
      ``DequeControl.release_eq, ``DequeControl.scan_eq, ``DequeControl.complete_eq, ``DequeControl.drained_eq,
      ``DequeControl.start_eq, ``DequeControl.dimensions, ``DequeControl.owns_eq, ``DequeControl.allocate_eq,
      ``Clang.tagChars_eq, ``Clang.sound, ``Clang.injective,
      ``Clang.Imported.read_all, ``Clang.Release.verifier_read, ``Clang.Release.round_trip,
      ``Clang.Reduction.recovered, ``Clang.Reduction.generated_source, ``Clang.Reduction.imports_read,
      ``RestrictedC.Verifier.Workspace.workspace_type,
      ``RestrictedC.Verifier.Workspace.external_type, ``RestrictedC.Verifier.Workspace.error_codes,
      ``RestrictedC.Verifier.Workspace.limits, ``Workspace.lookup_writeField,
      ``Workspace.too_large, ``Workspace.create_eq, ``Workspace.payload_bound,
      ``Workspace.bankError_eq, ``Workspace.bankError_finish, ``Workspace.enter_eq, ``Workspace.status_eq,
      ``Workspace.register_bound, ``Workspace.register_read, ``Workspace.register_write,
      ``Workspace.finish_eq, ``Workspace.resident_finish,
      ``Workspace.destroy_eq, ``Workspace.withMemory_eq,
      ``respond_funded, ``prepare_respond, ``execute_pooled, ``execute_standalone,
      ``resident_pooled, ``resident_standalone,
      ``BatchCursor.denied_eq, ``BatchCursor.reserve_supplied, ``BatchCursor.release_eq,
      ``PhysicalBody.report_eq,
      ``PhysicalBody.denied_bounds, ``PhysicalBody.available,
      ``DequeControl.storage_bounds, ``DequeControl.placement, ``DequeControl.cursor_bounds,
      ``DequeControl.arena_bounds, ``DeclaredWorkspace.array_zero,
      ``BatchCursor.reserve_bank, ``BatchCursor.reserve_table,
      ``DeclaredWorkspace.default_roundtrip, ``DeclaredWorkspace.default_payload,
      ``DeclaredWorkspace.default_length, ``DeclaredWorkspace.initial_view, ``DeclaredBanks.table_bounds,
      ``DeclaredWorkspace.allocation_bounds, ``ReleaseDirectory.arity_bound, ``BatchCursor.named_of_parse,
      ``DequeBanks.decode_layout, ``DequeBanks.round_trip, ``DequeBanks.descriptor, ``ReleaseDirectory.place_eq,
      ``DequeRoutines.decode_definitions, ``DequeRoutines.round_trip, ``DequeRoutines.alias_safe, ``ReleaseDirectory.alias_previous,
      ``DequeRoutines.first_alias, ``DequeRoutines.descriptor_bind, ``ReleaseDirectory.cursor_storage,
      ``ReleaseDirectory.programPreflight_eq,
      ``ReleaseDirectory.banks_bind, ``DequeRoutines.sizes_bind, ``ReleaseDirectory.definitions_eq,
      ``ReleaseDirectory.native_admit_eq, ``ReleaseDirectory.preflight_eq, ``ReleaseDirectory.complete_eq,
      ``ReleaseDirectory.scanRows_eq, ``ReleaseDirectory.scanRows_map, ``DeclaredBody.marker_eq,
      ``ReductionFields.scan_eq, ``ReleaseReductionFields.partitions,
      ``ReleaseDirectory.admitted_marker, ``ReleaseDirectory.admitted_ready,
      ``Dispatch.lookup_generator, ``Dispatch.generator_iff,
      ``Walk.start_iff, ``Walk.driver_iff, ``Walk.step_iff, ``Step.run_recovered,
      ``Walk.start_release_iff, ``Walk.driver_release_iff, ``Walk.step_release_iff,
      ``Walk.start_eq, ``Walk.driver_code, ``Step.call_eq, ``Walk.missing,
      ``BaseExec.switch_projection, ``HashExec.switch_projection, ``ReleaseRoute.switch_projection,
      ``ReleaseRoute.Test.label_value, ``ReleaseRoute.Test.matches_eq, ``Charge.spanUnits_eq,
      ``Walk.Returned.unique, ``Walk.result_eq,
      ``Physical.main_agrees,
      ``ReleaseMachine.sourcePolicy_eq,
      ``HeaderPredicate.marker_iff, ``HeaderPredicate.marker_selected, ``HeaderPredicate.marker_eq,
      ``Cursor.read_iff, ``Cursor.injective, ``Reader.take_source, ``Reader.byte_source,
      ``CursorIR.read_iff, ``CursorIR.byte_eq, ``CursorIR.span_eq, ``Reader.byte_iff, ``Reader.span_iff,
      ``Reader.load_eq, ``Reader.byte_spec, ``Reader.take_spec, ``Reader.borrowed_bytes,
      ``UlebRead.sound, ``UlebRead.round_trip, ``RegScript.Header.uleb_source, ``RegScript.Header.read_u32_eq,
      ``UlebIR.read_iff, ``UlebIR.generated, ``UlebIR.imported, ``UlebIR.decoded, ``UlebIR.bounds,
      ``UlebIR.step, ``UlebIR.insert_eq, ``UlebIR.advance_eq, ``UlebCursor.execute_live,
      ``UlebCursor.run_eq, ``Reader.word_bind, ``Reader.payload_step, ``Reader.byte_bind,
      ``Reader.payload_bind, ``Reader.u32_bind, ``Reader.field_word,
      ``CompactRead.sound, ``CompactRead.round_trip, ``PolicyRead.compact_source, ``PolicyRead.compact_step,
      ``CompactIR.generated, ``CompactIR.read_iff, ``CompactIR.decoded, ``CompactIR.digits_eq, ``CompactIR.long_eq,
      ``CompactIR.accept_eq, ``PolicyRead.compact_shifts, ``PolicyRead.compact_execute,
      ``LiteralRead.read_iff, ``PolicyRead.skip_literal_source, ``PolicyRead.variable_policy,
      ``LiteralIR.generated, ``LiteralIR.read_iff, ``LiteralIR.effect, ``LiteralIR.skip_eq,
      ``PolicyScan.read_iff, ``PolicyScan.imported, ``PolicyScan.selected, ``PolicyScan.decoded,
      ``PolicyScan.index_eq, ``PolicyScan.select_eq, ``PolicyScan.literal,
      ``PolicyScan.curve, ``PolicyScan.fixed, ``PolicyScan.marker, ``PolicyScan.execute_eq,
      ``HeaderOrdinary.scanPolicy_eq, ``PolicyRead.ordinary_policy,
      ``Reader.cursor_type, ``Reader.span_type, ``Driver.outcome_definition, ``Driver.frame_definition,
      ``Driver.walkState_definition, ``Driver.reader_definition, ``Charge.machine_type, ``Charge.result_type,
      ``RestrictedC.Verifier.Policy.curve_type, ``RestrictedC.Verifier.Policy.verifier_type,
      ``Charge.Decode.debit_injective, ``Charge.recovered_units, ``Charge.recovered_debit,
      ``Charge.recovered_repeat, ``Charge.repeatDebit_work, ``Charge.repeatDebit_eq,
      ``HeaderDispatch.repeat_eq, ``HeaderDispatch.policy_eq,
      ``HeaderOrdinary.base_args, ``HeaderOrdinary.policy_args,
      ``HeaderProgram.ordinary_eq, ``HeaderProgram.policyCall_eq, ``ReleaseMachine.sourceExecute_route,
      ``Physical.execute, ``Physical.policy,
      ``Physical.Source.consume, ``Physical.digits, ``DigitProgram.imported,
      ``DigitProgram.unpack_eq, ``DigitProgram.packedCharge_eq, ``DigitProgram.fill_eq, ``DigitProgram.output_eq,
      ``Physical.slice, ``Physical.Slice.operation_eq, ``Physical.Slice.checked_eq, ``ReleaseMachine.slice_eq,
      ``SliceBuffer.imported, ``SliceBuffer.loop_eq, ``SliceBuffer.fill_eq, ``SliceBuffer.output_eq,
      ``Physical.reduceBytes, ``Reduction.imported, ``Reduction.fields_eq, ``Reduction.output_eq,
      ``Physical.withInputs, ``Physical.Compare.operation_eq, ``Physical.Compare.price,
      ``Physical.withPair, ``Physical.operand_retained, ``PolicyInline.imported,
      ``PolicyInline.equal_fee, ``PolicyInline.binary_fee, ``PolicyInline.unary_fee,
      ``PolicyInline.literal_fee, ``PolicyInline.move_fee, ``PolicyInline.size_eq, ``PolicyInline.program_size,
      ``PolicyInline.compare_eq, ``PolicyInline.combine_eq, ``PolicyInline.test_eq,
      ``HeaderArms.round_trip, ``HeaderProgram.read_iff, ``HeaderProgram.selected_ok,
      ``HeaderProgram.round_trip, ``HeaderProgram.imported, ``HeaderProgram.selected_eq,
      ``HeaderInvoke.recovered, ``HeaderBatch.recovered, ``HeaderInvoke.direct_eq,
      ``HeaderInvoke.blocked_eq, ``HeaderInvoke.outside_eq, ``HeaderInvoke.result_eq,
      ``HeaderInvoke.read_eq, ``HeaderInvoke.finish_eq, ``HeaderBatch.allows_eq, ``HeaderBatch.result_eq,
      ``BankScan.read_iff, ``HeaderBankRead.round_trip, ``HeaderBankRead.fields, ``BankScan.selected,
      ``HeaderCompletion.scan_eq, ``BankScan.operands_eq,
      ``HeaderBank.allowed, ``HeaderBank.arguments_eq, ``HeaderBank.result_eq,
      ``Tree.same_iff, ``Tree.literal_sound, ``DeclaredBankOps.descriptor_types,
      ``DeclaredBankOps.Decode.sound, ``DeclaredBankOps.Decode.round_trip,
      ``DeclaredBankOps.recovered, ``DeclaredBankOps.recovered_trees, ``DeclaredBankOps.program_eq,
      ``DeclaredBankOps.opcode_exact, ``DeclaredBankOps.address_eq,
      ``DeclaredBankOps.age_kinds, ``DeclaredBankOps.same_operands,
      ``DeclaredBankOps.age_eq, ``DeclaredBankOps.word_age,
      ``DeclaredBankOps.write_guard, ``DeclaredBankOps.bankOp_eq,
      ``BankAddress.index_iff, ``BankAddress.slot_iff, ``Deque.index_source, ``Deque.physical_index,
      ``DeclaredBanks.fresh_fits, ``DeclaredBanks.publish_fits, ``DeclaredBanks.update_fits, ``DeclaredBanks.capture_fits,
      ``DeclaredBanks.slot_backed, ``DeclaredBanks.borrow_backed, ``DeclaredBanks.capture_backed,
      ``ResidentRegisters.withBanks_view, ``ResidentRegisters.captured_span,
      ``ResidentRegisters.put_preserves_span, ``ResidentRegisters.write_shared,
      ``ResidentRegisters.slot_eq, ``ResidentRegisters.slot_span,
      ``ResidentRegisters.File.store_shared, ``ResidentRegisters.File.store_pointer,
      ``ResidentRegisters.File.store_bank, ``ResidentRegisters.File.store_register,
      ``ResidentRegisters.File.input_eq, ``ResidentRegisters.File.storeInput_eq,
      ``ResidentRegisters.File.input_bytes, ``ResidentRegisters.File.bankInput_bytes,
      ``ResidentRegisters.File.bankInput_names, ``ResidentRegisters.ValueInput.pointer_valid,
      ``DeclaredBanks.capture_slots, ``ResidentRegisters.ValueInput.names.retain,
      ``Physical.preserves_segments, ``Physical.chain_result, ``Physical.path_result, ``Physical.Machine.retained,
      ``Physical.Machine.write_named, ``Physical.Machine.forward_eq, ``Physical.operandInput, ``Physical.move,
      ``Physical.pushRegister, ``Physical.replaceRegister, ``Physical.readRegister, ``Physical.popRegister,
      ``ResidentRegisters.File.computed_eq, ``ResidentRegisters.File.computed_view,
      ``ResidentRegisters.File.receive_eq, ``ResidentRegisters.File.popSpan_valid, ``ResidentRegisters.File.peekSpan_valid,
      ``ResidentRegisters.File.store_eq, ``ResidentRegisters.File.push_eq, ``ResidentRegisters.File.replace_eq,
      ``ResidentRegisters.File.peek_eq, ``ResidentRegisters.File.pop_eq, ``ResidentRegisters.File.capture_eq,
      ``ResidentRegisters.peek_span,
      ``DeclaredBanks.slot_source, ``BankAddress.slot_span, ``BankAddress.write_span,
      ``DeclaredBanks.Codec.sound, ``DeclaredBanks.Codec.round_trip, ``DeclaredBanks.codec_read,
      ``DeclaredBanks.RingCode.sound, ``DeclaredBanks.RingCode.round_trip, ``DeclaredBanks.ring_read,
      ``DeclaredBanks.put_eq, ``DeclaredBanks.push_list, ``DeclaredBanks.pop_eq, ``DeclaredBanks.peek_eq,
      ``MemoryServices.read_eval, ``MemoryServices.read_tree,
      ``BankRead.read_sound, ``BankRead.selector_sound, ``BankRead.read_round_trip,
      ``BankRead.selector_round_trip, ``Memory.byte_sound, ``Memory.byte_round_trip,
      ``Site.read_iff, ``Sighash.select_site_source, ``Sighash.select_view, ``Sighash.select_eq,
      ``SourceTable.sound, ``SourceTable.round_trip, ``MemoryServices.source_tree,
      ``RestrictedC.SourceProgram.route_valid, ``MemoryServices.source_valid,
      ``MemoryServices.decode_eq, ``MemoryServices.source_eq, ``OperandRead.read_iff,
      ``MemoryServices.operand_tree, ``MemoryServices.operand_eq, ``Destination.sound,
      ``Destination.round_trip, ``MemoryServices.write_tree, ``MemoryServices.write_eq,
      ``Cells.read_iff, ``CellWrite.cells_source,
      ``CellWrite.call_eq, ``CellWrite.memmove_read,
      ``MemoryServices.register_source, ``MemoryServices.register_write,
      ``SegmentRead.sound, ``SegmentRead.round_trip, ``MemoryServices.segments_tree,
      ``MemoryServices.append_eq, ``MemoryServices.segmentList_eq,
      ``MemoryServices.segmentList_loop, ``MemoryServices.segmentList_bound, ``MemoryServices.segments_eq, ``MemoryServices.segments_loop,
      ``MemoryServices.append_bound, ``MemoryServices.prefix_safe, ``MemoryServices.segments_bound,
      ``MemoryServices.group_total,
      ``MemoryServices.group_span, ``DeclaredBanks.append_capture,
      ``MemoryServices.consumption, ``MemoryServices.physical_consumption,
      ``StackMarker.scan, ``StackMarker.no_dispatch,
      ``BaseScan.vector_iff, ``BaseScan.base_iff, ``BaseScan.vector_round_trip, ``BaseScan.round_trip,
      ``BaseScan.vector_order, ``BaseScan.result_eq, ``BaseScan.run_eq, ``BaseScan.execute_eq,
      ``HeaderOrdinary.scanBase_eq, ``BaseScan.scanBase_frame,
      ``BaseScan.widths, ``BaseScan.table_bound,
      ``HeaderOrdinary.base_result, ``HeaderOrdinary.policy_result,
      ``ReleaseHeader.operands_eq, ``SliceFields.scan_eq, ``ReleaseExecHeader.execute_eq,
      ``HeaderCompletion.execute_eq, ``HeaderInvoke.arguments_eq, ``ReleaseControl.call_bound,
      ``ReleaseControl.ordinary_bytes, ``ReleaseControl.no_special_ordinary, ``ReleaseControl.bank_wire,
      ``HeaderControl.loop_limit, ``HeaderControl.branch_limit, ``HeaderControl.charge_eq,
      ``HeaderControl.too_long, ``HeaderControl.loop_args, ``HeaderControl.branch_args,
      ``HeaderDispatch.decoded, ``HeaderDispatch.split_eq, ``HeaderDispatch.marker_eq, ``HeaderDispatch.paid_eq,
      ``ReleaseScan.checkedHeader_eq, ``ReleaseScan.checkedStep_eq,
      ``FrameBranch.IR.round_trip, ``FrameBranch.IR.scan_first, ``FrameBranch.IR.packedCondition_eq,
      ``FrameBranch.IR.yes_fits, ``FrameBranch.IR.no_fits, ``FrameBranch.IR.midpoint_eq, ``FrameBranch.IR.bounds_eq,
      ``FrameBranch.IR.install_eq, ``FrameBranch.selected, ``ScanEngine.enterIf_eq,
      ``FrameRepeat.IR.round_trip, ``FrameRepeat.IR.scan, ``FrameRepeat.IR.active,
      ``FrameRepeat.scan, ``FrameRepeat.active, ``FrameRepeat.visits_eq, ``ScanEngine.enterRepeat_eq,
      ``Repeat.IR.round_trip, ``Repeat.IR.last, ``Repeat.IR.revisit, ``Repeat.call_eq,
      ``Repeat.revisit_executionStep,
      ``Step.sourceNext_last, ``Step.sourceNext_again,
      ``WordRead.decode_iff, ``WordRead.emitted, ``WordRead.release_iff,
      ``WordRead.round_trip, ``WordRead.shared, ``WordRead.byte_step, ``BaseValue.readUint_eq,
      ``Counted.suffix, ``Counted.fold, ``WordLoop.programs, ``WordLoop.read_uint, ``WordLoop.read_integer,
      ``WordLoop.operand_eq, ``WordLoop.index_eq, ``HashExec.readInteger_eq, ``ReleaseMachine.withIndex_eq,
      ``WordWrite.decode_iff, ``WordWrite.emitted, ``WordWrite.release_iff,
      ``WordWrite.round_trip, ``WordWrite.shared, ``WordWrite.run_eq,
      ``WordStore.programs, ``WordStore.fill_eq, ``WordStore.write_uint, ``WordStore.put_be,
      ``WordStore.serialize_eq, ``WordStore.pathBytes_eq, ``HashExec.PathRounds.address_eq,
      ``HashExec.PathRounds.stored_address, ``ReleaseHashRounds.leaf_eq,
      ``ValueJoin.decode_iff, ``ValueJoin.emitted, ``ValueJoin.release_iff,
      ``ValueJoin.round_trip, ``ValueJoin.shift_safe, ``BaseValue.joinWord_eq, ``ReleaseMachine.joinChecked_eq,
      ``ValueField.decode_iff, ``ValueField.emitted, ``ValueField.release_iff,
      ``ValueField.round_trip, ``ValueField.accesses, ``BaseValue.fieldAt_eq,
      ``ValueDigits.decode_iff, ``ValueDigits.emitted, ``ValueDigits.release_iff,
      ``ValueDigits.round_trip, ``ValueDigits.access, ``ReleaseMachine.digitsOut_eq,
      ``ReleaseMachine.sliceOut_eq,
      ``ValueOperand.sum_safe, ``Physical.segment_sizes, ``Physical.segment_total,
      ``HashVector.total_iff, ``HashVector.total_emitted, ``HashVector.total_release_iff,
      ``HashVector.decode_iff, ``HashVector.emitted, ``HashVector.release_iff,
      ``WordRead.checked_iff, ``WordRead.integer_emitted, ``WordRead.integer_release_iff,
      ``WordWrite.address_iff, ``WordWrite.address_emitted, ``WordWrite.address_release_iff,
      ``Digest.release_iff, ``HashExec.release_iff,
      ``ChainRound.decode_iff, ``ChainRound.emitted, ``ChainRound.release_iff,
      ``HashChain.decode_iff, ``HashChain.emitted, ``HashChain.release_iff,
      ``decodeWordHandler.rebuild, ``decodeWordHandler.unique,
      ``HashPath.decode_iff, ``HashPath.emitted, ``HashPath.release_iff,
      ``HashVector.round_trip, ``HashVector.total_eq, ``SpanLength.program, ``SpanLength.total_length,
      ``SpanLength.measure_eq, ``Physical.preserves_measured,
      ``Digest.program, ``Digest.digest, ``Digest.invoke_eq, ``Digest.call_eq,
      ``VectorCode.program, ``VectorCode.packed_imported, ``Physical.Vector.correct,
      ``Price.sound, ``Price.injective, ``Compute.recovered, ``Compute.code_eq,
      ``Compute.signatures, ``Compute.arguments,
      ``Charge.spanUnits_exact, ``Digest.blocks_eq, ``Compute.padding_eq, ``Compute.blocks_eq,
      ``Compute.helpers_eq, ``Compute.vector_eq, ``Compute.chain_eq, ``Compute.logical_eq, ``Compute.path_eq,
      ``RestrictedC.Pricing.Op.exact, ``RestrictedC.Pricing.Program.exact,
      ``HashScratch.Counter.initial, ``HashScratch.Counter.store, ``HashScratch.Counter.read,
      ``HashScratch.digest_length, ``HashScratch.prefix_length, ``Physical.hash_preserves,
      ``PathLoop.finish_eq, ``PathLoop.offset_eq, ``PathLoop.leaf_eq, ``PathLoop.parent_eq,
      ``PathLoop.outcome_write, ``PathLoop.loop_eq, ``PathLoop.run_eq, ``PathLoop.execute_eq,
      ``PathCode.program, ``PathCode.imported, ``PathCode.code_eq,
      ``PathPrice.siblingBytes_eq, ``PathPrice.preimage_eq, ``PathPrice.meter_eq,
      ``Price.pad_exact, ``Price.declared_chain_safe, ``Price.declared_path_safe,
      ``Price.before_guard,
      ``ReleaseMachine.sourceVector_eq, ``ReleaseMachine.sourceChain_eq, ``ReleaseMachine.sourcePath_eq,
      ``PortableChain.program, ``PortableChain.decoded, ``PortableChain.loaded, ``PortableChain.spans,
      ``PortableChain.empty, ``PortableChain.digest_chain, ``PortableChain.execute_eq,
      ``ChainRound.round_trip, ``ChainRound.counter_eq, ``ChainRound.bounds, ``HashExec.rounds_eq,
      ``Physical.operand_size,
      ``HashPath.round_trip, ``HashPath.inputs, ``HashPath.first, ``HashPath.rounds, ``HashPath.width_bounds,
      ``HashPath.fits_iff, ``HashPath.level_bounds, ``HashExec.PathRounds.inputs_eq, ``HashExec.PathRounds.levels_eq,
      ``ScriptNumber.emitted, ``ScriptNumber.decode_iff, ``ScriptNumber.release_iff,
      ``ScriptEncode.emitted, ``ScriptEncode.decode_iff, ``ScriptEncode.release_iff,
      ``PolicyLock.emitted, ``PolicyLock.decode_iff, ``PolicyLock.release_iff,
      ``UnsignedWord.read_emitted, ``UnsignedWord.read_iff, ``UnsignedWord.read_release_iff,
      ``UnsignedWord.write_emitted, ``UnsignedWord.write_iff, ``UnsignedWord.write_release_iff,
      ``WordBytes.address_bounds, ``WordBytes.read_eq, ``WordBytes.fill_outside, ``WordBytes.write_eq,
      ``WordBoundary.emitted, ``WordBoundary.decode_iff, ``WordBoundary.release_iff,
      ``PolicyTruth.decode_iff, ``PolicyTruth.release_iff,
      ``PolicyBytes.emitted, ``PolicyBytes.decode_iff, ``PolicyBytes.release_iff,
      ``Curves.load_emitted, ``Curves.load_decode_iff, ``Curves.load_release_iff,
      ``Curves.verify_emitted, ``Curves.verify_decode_iff, ``Curves.verify_release_iff,
      ``PolicyCode.putBool.release_iff, ``PolicyCode.writeWord.release_iff,
      ``PolicyCode.numericOperand.release_iff, ``PolicyCode.productHigh.release_iff,
      ``PolicyCode.arithmetic.release_iff, ``ReleaseRoute.release_iff,
      ``ReleaseArithmetic.value_eq, ``ReleaseArithmetic.put_eq, ``ReleaseArithmetic.putBool_eq,
      ``ReleaseArithmetic.high_eq, ``ReleaseArithmetic.execute_eq,
      ``PolicyWork.byte_price, ``PolicyWork.descriptor_price, ``PolicyWork.limb_counts,
      ``PolicyTruth.round_trip, ``TruthValue.packed_eq, ``PolicyBytes.round_trip, ``PolicyBytes.bounds,
      ``ByteValues.byte_eq, ``ByteValues.cost_eq, ``ReleaseMachine.bytesOp_eq,
      ``ScriptNumber.round_trip, ``ScriptNumber.bounds, ``PolicyExec.Number.decode_eq,
      ``ScriptEncode.round_trip, ``PolicyExec.Word.room, ``PolicyExec.Word.encode_eq,
      ``PolicyLock.round_trip, ``PolicyLock.shifts, ``PolicyExec.Timelock.evaluate_eq,
      ``Curves.load_round_trip, ``Curves.descriptor_bounds, ``Curves.loadDeclared_eq,
      ``Curves.verify_round_trip, ``Curves.estimates_fit, ``Curves.schnorrInputs_eq,
      ``Physical.StoredCurve.named_domain, ``Physical.StoredCurve.explicit_domain,
      ``Physical.StoredCurve.canonical, ``Curves.services_domain, ``Curves.services_schnorr,
      ``ReleaseMachine.signature_eq, ``WordBoundary.round_trip, ``ReleaseBoundary.signed_buffer,
      ``ReleaseBoundary.compact_buffer, ``ReleaseBoundary.execute_eq,
      ``ChainCall.program, ``ChainCall.imported, ``ChainCall.code_eq, ``ChainCall.rounds_eq,
      ``ChainCall.installed, ``ChainCall.invoke_eq,
      ``HashChain.round_trip, ``HashChain.scratch, ``HashChain.counter_eq, ``HashChain.size_eq,
      ``ValueConcat.decode_iff, ``ValueConcat.emitted, ``ValueConcat.release_iff,
      ``ValueConcat.round_trip, ``ValueConcat.charged, ``ValueConcat.copy_bounds, ``ValueConcat.output_eq,
      ``VerifyEqual.decode_iff, ``VerifyEqual.emitted, ``VerifyEqual.release_iff,
      ``VerifyEqual.round_trip, ``VerifyEqual.cost_eq, ``VerifyEqual.equalBytes_eq,
      ``Sighash.round_trip, ``Sighash.lookup_eq, ``Sighash.call_eq, ``ReleaseMachine.sourceOrdinary_eq,
      ``Dispatch.unique_names, ``Dispatch.lookup_import, ``Dispatch.read_lookup_iff,
      ``BaseExec.release_iff, ``decodeHandler.rebuild, ``decodeHandler.unique, ``decodeHandler.exact_iff,
      ``Sighash.emitted, ``Sighash.decode_iff, ``Sighash.release_iff,
      ``Sighash.select_image, ``Sighash.Cache.install_byte, ``ResidentRegisters.File.digest_row,
      ``ResidentRegisters.File.receive_digest, ``ResidentRegisters.File.store_digest, ``Physical.writeDigest,
      ``RoutineScan.round_trip, ``RoutineScan.selected_eq, ``RoutineScan.observe_eq, ``RoutineScan.guard_iff,
      ``RoutineScan.measure_eq, ``DeclaredBody.scanSource_eq,
      ``RoutineCall.round_trip, ``RoutineCall.selected_eq, ``RoutineCall.start_eq, ``RoutineCall.guard32_eq,
      ``DeclaredWalk.fits_eq, ``DeclaredWalk.callSource_eq,
      ``Dispatch.Resolves.iff, ``Dispatch.Resolves.tree, ``Dispatch.Resolves.select_ok,
      ``BatchCode.row, ``Tree.literal_complete, ``BatchDecode.sound, ``BatchDecode.read_iff,
      ``BatchDecode.round_trip, ``BatchDecode.recovered,
      ``BatchDecode.release_iff, ``BatchDecode.selected_ok, ``BatchDecode.program_eq,
      ``BatchRead.argument_bind, ``BatchRead.afterId_bind, ``BatchRead.record_bind,
      ``BatchRead.scan_eq, ``BatchRead.checked_eq, ``ReleaseControl.call_wire, ``ReleaseControl.batch_wire,
      ``ReleaseCalls.alias_marker, ``ReleaseCalls.call_descends, ``ReleaseCalls.batch_descends,
      ``ReleaseCalls.shadow_start, ``ReleaseCalls.shadow_write, ``ReleaseCalls.shadow_return,
      ``ReleaseCalls.batch_context, ``ReleaseCalls.restore_state, ``ReleaseCalls.restore_register,
      ``RoutineCall.available, ``RoutineCall.saved_depth, ``RoutineCall.return_edge,
      ``ReleaseBatch.record_short, ``ReleaseBatch.records_fuel, ``ReleaseBatch.wireVisit_fuel,
      ``ReleaseBatch.directArgs_eq, ``ReleaseBatch.argument_eq, ``ReleaseBatch.nativeReplay_eq,
      ``ReleaseBatch.admitted_eq, ``ReleaseBatch.native_eq,
      ``BatchAge.change_eq, ``BatchAge.age_eq, ``BatchAge.distance_eq, ``BatchAge.lossless,
      ``BatchAge.argument_bind, ``BatchCursor.peek_bound, ``BatchCursor.load_inside,
      ``Physical.cursorNext_word, ``Physical.moveCursor_step, ``Physical.moveCursor_outside,
      ``Physical.moveCursor_live, ``Physical.moveCursor_peek, ``Physical.moveCursor_write,
      ``Physical.Machine.memory_stable, ``ResidentRegisters.File.restore_view,
      ``Physical.Machine.get, ``Physical.Machine.put, ``Physical.Machine.reset,
      ``BatchCursor.replay_overlay, ``BatchCursor.replay_shared,
      ``BatchCursor.cursor_byte, ``BatchCursor.replay_outside, ``BatchCursor.replay_bank,
      ``BatchCursor.arguments_bind, ``BatchCursor.visit_eq, ``BatchCursor.replay_eq, ``BatchCursor.replayFrame_eq,
      ``ResidentRegisters.File.put_staged, ``ResidentRegisters.File.receive_computed,
      ``ResidentRegisters.File.computed_rebase, ``BatchCursor.replay_named,
      ``Physical.Machine.borrow_saved, ``BatchCursor.transfer_eq, ``Physical.cell_services,
      ``BatchCursor.leave_frame,
      ``BatchCursor.reserve_slots, ``BatchScratch.replay_fits, ``BatchCursor.returned, ``BatchCursor.main_eq,
      ``ReleaseScan.callsWalk, ``BatchPeak.round_trip, ``BatchPeak.update_eq,
      ``BatchScratch.preflight_trace, ``BatchScratch.preflight_eq,
      ``ExecRange.mainWalk, ``DeclaredWalk.main_eq,
      ``Reserve.round_trip, ``Reserve.early, ``Reserve.run_eq, ``Reserve.single_eq,
      ``Declared.exit_state, ``Declared.run_eq, ``imported_pooled, ``imported_standalone] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

/- Check the paths claimed in PROOF_TRUST.md separately from the
axiom inventory. Following declaration bodies keeps a standalone
audit of a lemma from counting as its use in an entry proof. -/
open Lean in
private partial def proofDependencies (env : Environment) (name : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains name then return seen
  if !((`RegScript).isPrefixOf name || (`_private.RegScript).isPrefixOf name) then return seen
  let mut used := seen.insert name
  let some info := env.find? name | return used
  let some body := info.value? (allowOpaque := true) | return used
  for dep in body.getUsedConstants do
    used := proofDependencies env dep used
  return used

open Lean in
run_cmd do
  let env ← getEnv
  for (entry,defined) in [(``pooled_placed,``pooled_defined), (``standalone_placed,``standalone_defined)] do
    let used := proofDependencies env entry {}
    for proof in [defined, ``SameSupply.request, ``witness_eq, ``CellWrite.Represents.load] do
      unless used.contains proof do
        throwError "{entry} no longer depends on {proof}"
  for entry in [``pooled_defined, ``standalone_defined] do
    let used := proofDependencies env entry {}
    for proof in [``verify_call, ``respond_report, ``Physical.checkedEngine_eq,
        ``Physical.Source.load_defined, ``ResidentRegisters.value_defined, ``CellWrite.Span.read_eq,
        ``Physical.write_defined, ``ResidentRegisters.File.storeInput_defined,
        ``ResidentRegisters.peek_defined, ``ResidentRegisters.readSlot_defined,
        ``BatchCursor.move_defined] do
      unless used.contains proof do
        throwError "{entry} no longer depends on {proof}"
  for entry in [``imported_pooled, ``imported_standalone, ``resident_pooled, ``resident_standalone] do
    let used := proofDependencies env entry {}
    for proof in [``BaseExec.switch_projection, ``HashExec.switch_projection, ``ReleaseRoute.switch_projection,
        ``Dispatch.selectedTree, ``Dispatch.lookup_generator, ``Dispatch.generator_iff,
        ``Clang.Release.walk_read, ``Walk.start_selected, ``Walk.driver_selected,
        ``Walk.step_selected, ``Step.run_recovered, ``Step.call_eq,
        ``Repeat.IR.round_trip, ``Repeat.IR.last, ``Repeat.IR.revisit, ``Repeat.call_eq,
        ``FrameBranch.selected, ``FrameBranch.IR.round_trip, ``FrameBranch.IR.yes_fits,
        ``FrameBranch.IR.no_fits, ``FrameBranch.IR.midpoint_eq, ``FrameBranch.IR.bounds_eq,
        ``FrameBranch.IR.packedCondition_eq, ``FrameBranch.IR.install_eq, ``FrameBranch.IR.scan_first,
        ``ScanEngine.enterIf_eq,
        ``FrameRepeat.IR.round_trip, ``FrameRepeat.scan, ``FrameRepeat.active, ``ScanEngine.enterRepeat_eq,
        ``CursorIR.read_iff, ``CursorIR.byte_eq, ``CursorIR.span_eq, ``Reader.byte_iff, ``Reader.span_iff,
        ``Reader.load_eq, ``Reader.take_eq, ``Clang.Helpers.memory_read,
        ``UlebIR.read_iff, ``UlebIR.generated, ``UlebIR.imported,
        ``UlebIR.decoded, ``UlebIR.bounds, ``UlebIR.step, ``UlebIR.insert_eq, ``UlebIR.advance_eq,
        ``UlebCursor.execute_live, ``UlebCursor.run_eq, ``Reader.word_bind,
        ``CompactIR.generated, ``CompactIR.read_iff, ``CompactIR.decoded, ``CompactIR.digits_eq, ``CompactIR.long_eq,
        ``CompactIR.accept_eq, ``PolicyRead.compact_shifts, ``PolicyRead.compact_execute,
        ``PolicyRead.compact_step, ``Clang.Helpers.reader_read,
        ``LiteralIR.generated, ``LiteralIR.read_iff, ``LiteralIR.effect, ``LiteralIR.skip_eq,
        ``PolicyScan.read_iff, ``PolicyScan.imported, ``PolicyScan.selected, ``PolicyScan.decoded,
        ``PolicyScan.index_eq, ``PolicyScan.select_eq, ``PolicyScan.literal,
        ``PolicyScan.curve, ``PolicyScan.fixed, ``PolicyScan.marker, ``PolicyScan.execute_eq,
        ``Walk.Returned.unique, ``Walk.result_eq,
        ``Physical.main_agrees,
        ``ReleaseMachine.sourcePolicy_eq,
        ``Site.read_iff, ``Sighash.select_site_source,
        ``Sighash.select_view, ``Sighash.select_eq,
        ``HeaderPredicate.marker_iff, ``HeaderPredicate.marker_selected, ``HeaderPredicate.marker_eq,
        ``BaseScan.vector_iff, ``BaseScan.base_iff, ``BaseScan.vector_round_trip, ``BaseScan.round_trip,
        ``BaseScan.vector_order, ``BaseScan.result_eq, ``BaseScan.run_eq, ``BaseScan.execute_eq,
        ``HeaderInvoke.blocked_eq, ``HeaderInvoke.outside_eq, ``HeaderInvoke.read_eq, ``HeaderInvoke.result_eq,
        ``HeaderBatch.allows_eq, ``HeaderBatch.result_eq,
        ``HeaderOrdinary.scanBase_eq, ``BaseScan.scanBase_frame,
        ``HeaderOrdinary.scanPolicy_eq, ``PolicyRead.ordinary_policy,
        ``BankScan.read_iff, ``HeaderBankRead.round_trip, ``HeaderBankRead.fields, ``BankScan.selected,
        ``HeaderCompletion.scan_eq, ``BankScan.operands_eq, ``HeaderBank.result_eq,
        ``Clang.Release.batch_read, ``BatchCode.row, ``BatchCode.argument, ``BatchCode.visit, ``BatchCode.frame,
        ``Tree.literal_complete, ``BatchDecode.sound, ``BatchDecode.read_iff, ``BatchDecode.round_trip,
        ``BatchDecode.release_iff, ``BatchDecode.selected_ok, ``BatchDecode.program_eq,
        ``BatchPeak.round_trip, ``BatchPeak.update_eq, ``ReleaseBatch.nativeReplay_eq,
        ``ReleaseControl.call_wire, ``ReleaseBatch.directArgs_eq, ``HeaderInvoke.direct_eq,
        ``DequeBanks.decode_layout, ``DequeBanks.round_trip, ``DequeBanks.fields,
        ``DequeRoutines.decode_definitions, ``DequeRoutines.round_trip, ``DequeRoutines.lookback_eq,
        ``DequeControl.round_trip, ``DequeControl.scan_eq, ``Dispatch.Resolves.select_ok,
        ``RoutineScan.selected_eq, ``RoutineScan.measure_eq, ``RoutineCall.selected_eq,
        ``RoutineCall.guard32_eq, ``RoutineCall.start_eq,
        ``HeaderDispatch.split_eq, ``HeaderDispatch.repeat_eq, ``HeaderDispatch.policy_eq,
        ``HeaderOrdinary.base_args, ``HeaderOrdinary.policy_args,
        ``HeaderProgram.ordinary_eq, ``HeaderProgram.policyCall_eq, ``ReleaseMachine.sourceExecute_route,
        ``ReleaseMachine.sourceOrdinary_eq, ``Physical.execute, ``Physical.policy,
        ``Physical.Source.consume, ``Physical.digits, ``DigitProgram.imported,
        ``DigitProgram.unpack_eq, ``DigitProgram.packedCharge_eq, ``DigitProgram.fill_eq, ``DigitProgram.output_eq,
        ``Physical.slice, ``Physical.Slice.operation_eq, ``Physical.Slice.checked_eq, ``ReleaseMachine.slice_eq,
        ``SliceBuffer.imported, ``SliceBuffer.loop_eq, ``SliceBuffer.fill_eq, ``SliceBuffer.output_eq,
        ``Physical.reduceBytes, ``Reduction.imported, ``Reduction.fields_eq, ``Reduction.output_eq,
        ``ReleaseReduction.writeResult_eq, ``ReleaseReduction.bounded, ``ReleaseReduction.fold_bound,
        ``Physical.withInputs, ``Physical.Compare.operation_eq, ``Physical.Compare.price,
        ``Physical.withPair, ``Physical.operand_retained, ``PolicyInline.imported,
        ``PolicyInline.equal_fee, ``PolicyInline.binary_fee, ``PolicyInline.unary_fee,
        ``PolicyInline.literal_fee, ``PolicyInline.move_fee, ``PolicyInline.size_eq,
        ``PolicyInline.compare_eq, ``PolicyInline.combine_eq, ``PolicyInline.test_eq,
        ``ReleaseArithmetic.putBool_eq, ``ReleaseArithmetic.put_eq,
        ``HeaderArms.round_trip, ``HeaderProgram.read_iff, ``HeaderProgram.imported, ``HeaderProgram.round_trip,
        ``HeaderDispatch.decoded, ``HeaderDispatch.marker_eq,
        ``HeaderProgram.selected_ok, ``HeaderProgram.selected_eq, ``ReleaseExecHeader.execute_eq,
        ``HeaderCompletion.execute_eq, ``HeaderInvoke.arguments_eq, ``HeaderInvoke.finish_eq,
        ``ReleaseControl.call_bound, ``ReleaseControl.ordinary_bytes,
        ``ReleaseControl.no_special_ordinary, ``ReleaseControl.bank_wire,
        ``DeclaredBankOps.opcode_exact, ``DeclaredBankOps.address_eq, ``DeclaredBankOps.age_kinds,
        ``DeclaredBankOps.same_operands, ``HeaderBank.arguments_eq, ``HeaderDispatch.paid_eq,
        ``ReleaseControl.batch_wire, ``BatchScratch.replay_fits, ``BatchCursor.leave_frame, ``BatchCursor.main_eq,
        ``input_code, (if entry == ``imported_pooled || entry == ``resident_pooled then
          ``pooled_code else ``standalone_code),
        ``ResidentRegisters.File.store_register, ``ResidentRegisters.File.store_shared,
        ``Physical.chain_result, ``Physical.path_result, ``Physical.preserves_segments,
        ``HashScratch.Counter.read, ``Physical.hash_preserves, ``PathLoop.offset_eq,
        ``PathLoop.finish_eq, ``PathLoop.leaf_eq, ``PathLoop.parent_eq, ``PathLoop.outcome_write,
        ``PathLoop.loop_eq, ``PathLoop.run_eq, ``PathLoop.execute_eq,
        ``PathCode.imported, ``PathPrice.siblingBytes_eq, ``PathPrice.preimage_eq,
        ``Compute.signatures, ``Compute.arguments,
        ``Price.before_guard, ``PathPrice.meter_eq, ``Physical.operand_size,
        ``Physical.segment_sizes, ``SpanLength.total_length, ``Physical.preserves_measured,
        ``HashVector.total_ok, ``HashVector.decoded, ``WordRead.checked_ok, ``WordWrite.address_ok,
        ``HashChain.decoded, ``HashPath.decoded,
        ``ScriptNumber.decoded, ``ScriptEncode.decoded, ``PolicyLock.decoded,
        ``UnsignedWord.read_ok, ``UnsignedWord.write_ok, ``WordBytes.read_eq, ``WordBytes.write_eq,
        ``WordBoundary.decoded, ``TruthValue.packed_eq, ``ReleaseWords.truth, ``ReleaseWords.predicate, ``PolicyBytes.decoded,
        ``Curves.load_decoded, ``Curves.verify_decoded, ``Curves.loadDeclared_eq, ``Curves.schnorrInputs_eq,
        ``Physical.StoredCurve.named_domain, ``Physical.StoredCurve.explicit_domain,
        ``Physical.StoredCurve.canonical, ``Curves.services, ``CurveLoad.installed,
        ``Physical.curve, ``Physical.signature,
        ``PolicyWork.descriptor_price, ``PolicyWork.byte_price,
        ``PolicyCode.selected, ``PolicyCode.putBool, ``PolicyCode.writeWord, ``PolicyCode.numericOperand,
        ``PolicyCode.productHigh, ``PolicyCode.arithmetic, ``Clang.Release.policy_read,
        ``ReleaseRoute.Test.label_value, ``ReleaseRoute.Test.matches_eq,
        ``ReleaseArithmetic.execute_eq, ``ReleaseArithmetic.high_eq, ``ReleaseBoundary.execute_eq,
        ``ReleaseBoundary.compact_buffer, ``Charge.spanUnits_eq,
        ``Digest.digest, ``HashFields.scan_eq, ``ReleaseHashFields.read, ``SliceFields.scan_eq,
        ``ReleaseSliceFields.decode, ``Physical.segmentList_sizes,
        ``VectorCode.packed_imported, ``Physical.Vector.correct,
        ``ChainCall.imported, ``ChainCall.rounds_eq, ``ChainCall.installed, ``ChainCall.invoke_eq,
        ``ChainRound.decoded, ``PortableChain.decoded, ``PortableChain.digest_chain, ``PortableChain.execute_eq,
        ``RestrictedC.Verifier.Value.field_source, ``ValueField.decoded,
        ``RestrictedC.Verifier.Value.digits_source, ``ValueDigits.decoded,
        ``RestrictedC.Verifier.Value.read_uint_source, ``WordRead.direct_ok,
        ``WordLoop.read_uint, ``WordLoop.read_integer,
        ``RestrictedC.Verifier.Value.write_uint_source, ``WordWrite.checked_ok,
        ``WordStore.write_uint, ``WordStore.put_be, ``ReleaseHashRounds.leaf_eq,
        ``RestrictedC.Verifier.Value.join_bits_source, ``ValueJoin.decoded,
        ``RestrictedC.Verifier.Value.join_source, ``ValueConcat.decoded, ``ValueConcat.charged,
        ``RestrictedC.Verifier.Value.reduce_bytes_source, ``ReleaseReduction.reduce,
        ``RestrictedC.Verifier.Value.verify_equal_source, ``VerifyEqual.decoded,
        ``RestrictedC.Verifier.Value.sighash_source,
        ``Sighash.decoded, ``Sighash.lookup_eq, ``Physical.sigHash, ``Physical.writeDigest,
        ``ResidentRegisters.File.digest_row, ``ResidentRegisters.File.store_digest,
        ``ResidentRegisters.File.receive_digest,
        ``DeclaredBanks.capture_slots,
        ``Physical.Machine.retained, ``ResidentRegisters.ValueInput.names.retain,
        ``MemoryServices.operand_tree, ``Physical.operandInput,
        ``MemoryServices.read_tree, ``ResidentRegisters.File.bankInput_names,
        ``ResidentRegisters.File.store_bank, ``Physical.Machine.forward_eq, ``MemoryServices.write_tree,
        ``ResidentRegisters.File.popSpan_valid, ``ResidentRegisters.File.peekSpan_valid,
        ``ResidentRegisters.write_shared, ``ResidentRegisters.File.receive_computed,
        ``Physical.Machine.borrow_saved, ``BatchCursor.replay_named, ``BatchCursor.replay_shared,
        ``Physical.moveCursor_step, ``Physical.Machine.memory_stable, ``BatchCursor.transfer_eq,
        ``ResidentRegisters.File.restore_view, ``ReleaseDirectory.arity_bound,
        ``DeclaredBanks.table_bounds, ``DeclaredWorkspace.initial_view, ``DeclaredBody.reserved_eq,
        ``DeclaredWorkspace.backed_table, ``DeclaredWorkspace.array_zero] do
      unless used.contains proof do
        throwError "{entry} no longer depends on {proof}"

end RegScript.CSource.Public
