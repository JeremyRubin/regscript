import WalkExecAllCallBody
import VerifierExecBatchPeek
import WalkExecAllBankStep
import WalkExecAllBankIndexed
import WalkExecAllBankPop
import WalkExecAllBankPush
import WalkExecAllBankEdit
import WalkExecAllBankRead
import WalkExecAllBankCount
import VerifierExecBankCount
import VerifierExecBankPop
import VerifierExecBankPush
import VerifierExecBankEdit
import VerifierExecBankRead
import VerifierExecBankDispatch
import VerifierExecBankKind
import VerifierExecBankAge
import VerifierExecBankAgeOrdinal
import VerifierExecBankAgeRegister
import VerifierExecBankAgeWord
import VerifierExecBankCursorCall
import VerifierLeaf
import WalkExecAllServiceInitial
import WalkExecAllOrdinaryBodies
import WalkExecAllMove
import VerifierReplay
import WalkExecAllBaseLinked
import WalkExecConstantLinked
import VerifierPushRoute
import WalkExecAllPushBody
import VerifierPush
import WalkExecAllStringBody
import WalkExecAllLiteralBody
import WalkExecStringLinked
import VerifierPolicyConst
import WalkExecAllWriteValue
import WalkExecAllSize
import VerifierPolicySize
import VerifierPolicyWriteWord
import VerifierPolicyUnary
import VerifierPolicyPutBool
import WalkExecAllPair
import VerifierPolicyPairBool
import VerifierPolicyPairScan
import VerifierPolicyPairEqual
import VerifierPolicyPairEqualFinish
import WalkExecAllByte
import VerifierPolicyByteFetch
import VerifierPolicyByteUnary
import VerifierPolicyByteBinary
import VerifierPolicyByteCharge
import VerifierPolicyByteWriter
import WalkExecAllArith
import VerifierPolicyArithRead
import VerifierPolicyNumber
import VerifierPolicyArithResult
import WalkExecAllProduct
import VerifierProductEntry
import VerifierProductRead
import VerifierProductNumber
import VerifierProductMul
import VerifierProductMulAccumulate
import VerifierProductWrite
import WalkExecAllSliceBodies
import VerifierExecSliceEntry
import VerifierExecSliceDecode
import VerifierExecSliceCharge
import VerifierExecSliceSource
import VerifierExecSliceRange
import VerifierExecSlicePad
import VerifierExecSliceBits
import VerifierExecSliceWrite
import WalkExecAllDigitsBody
import VerifierExecDigitsRead
import VerifierExecDigitsCharge
import VerifierExecDigitsBits
import VerifierExecDigitsWrite
import WalkExecAllVerifyEqual
import VerifierExecVerifyEqualRead
import VerifierExecVerifyEqualCompare
import WalkExecAllJoinBody
import VerifierExecJoin
import VerifierExecSegmentEntry
import VerifierExecSegmentCharge
import VerifierExecSegmentSelect
import VerifierExecSegmentPlural
import VerifierExecSegmentSingle
import WalkExecAllJoinBits
import VerifierExecJoinBitsRead
import VerifierExecJoinBitsWords
import VerifierExecJoinBitsShift
import VerifierExecWriteUint
import WalkExecAllRead
import WalkExecAllArg
import WalkExecAllLoad32
import WalkExecAllLoadCompact
import VerifierExecPolicyWordRoute
import VerifierExecPolicyArg
import VerifierExecPolicyLoadCompact
import VerifierExecPolicyLoad32
import VerifierExecPolicyLoad32Write
import VerifierExecReadStream
import WalkExecAllPackCompact
import WalkExecAllPackCompactWord
import WalkExecAllUnpack
import VerifierExecPolicyPackRead
import VerifierExecPolicyPackCompact
import VerifierExecPolicyUnpack
import VerifierExecPolicyPackWord
import VerifierExecPolicyScriptDecode
import VerifierExecPolicyScriptEncode
import WalkExecAllReduction
import VerifierExecReductionRead
import VerifierExecReductionLoop
import VerifierExecReductionWrite

/-! Bind the full-state replay to the linked release. The bank dispatcher
  covers all eight operations. The remaining premise covers routine bodies. -/
namespace RegScript.RV64.SailProof.WalkBatch.Preflight.Replay

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open ReleaseBatch ReleaseControl

open Verifier CSource.Charge

variable {domain : Nat → Prop} {v caller : Registers} {pc owner workspace length slots fee pos origin : Nat}
  {width lengths storage : Nat} {work : Work} {initial : RAM} {stream program : Bytes}
  {dir : ReleaseControl.Directory} {effects : ReleaseControl.Effects State} {defs : List Routine}
  {services : ReleaseMachine.Host → ReleaseControl.Effects State} {host : ReleaseMachine.Host}

abbrev releaseMain (domain : Nat → Prop) (v caller : Registers) (pc owner : Nat)
    (program : Bytes) (dir : ReleaseControl.Directory) (workspace width length : Nat)
    (initial : RAM) (work : Work) : Main :=
  ⟨text, domain, v, caller, pc, routineScanSite, walkStart, owner, program, dir,
    dataAddress, rodata, workspace, width, length, initial, work⟩

/-- Keep the concrete storage and separation facts available to handlers.
    The allocated addresses range over both storage plans. -/
structure Setup (domain : Nat → Prop) (v caller : Registers) (pc : Nat)
    (program : Bytes) (workspace slots width : Nat) (initial : RAM) (work : Work) : Prop where
  input : DequeInput domain v caller pc initial program dataAddress rodata work workspace
  arena : ArenaSpace domain v workspace slots width
  apart : WorkspaceSeparation workspace slots width (caller 11) program.length dataAddress rodata.length
  stack : MoveSpace domain v (caller 11) program.length rodata.length workspace width
  gap : workspace+workspaceSize slots width ≤ v 2-execStackDepth ∨ v 2+22576 ≤ workspace
  capacity : workspace+workspaceSize slots width < 2^64
  programLength : readLE initial 8 (v 10+88) = program.length

theorem Setup.endPtr (env : Setup domain v caller pc program workspace slots width initial work) :
    workspace+(4080+15*width) < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) env.capacity

theorem Setup.args (env : Setup domain v caller pc program workspace slots width initial work) :
    ArgSpace domain v workspace width (caller 11) program.length := by
  have := env.stack.room
  have := env.stack.wire
  have := env.stack.cells
  have space : WriteSpace domain v := ⟨by omega,
    fun i lo hi => env.stack.mapped i (by omega) (by omega)⟩
  exact env.arena.argSpace space (by unfold OutsideWrite; omega)
    env.input.nonnull (by unfold OutsideWrite; omega) env.input.wireSafe env.apart.wire

theorem Setup.constantArgs (env : Setup domain v caller pc program workspace slots width initial work) :
    ArgSpace domain v workspace width dataAddress rodata.length := by
  have := env.stack.rom
  exact env.arena.argSpace env.args.toWriteSpace env.args.away (by decide)
    (by unfold OutsideWrite; change 0x1b078 + rodata.length ≤ _ ∨ _ ≤ 0x1b078; omega)
    env.input.constants env.apart.rom

theorem Setup.handlers
    (env : Setup domain v caller pc program workspace slots width initial work)
    (resident : width = 520) :
    let e := releaseMain domain v caller pc owner program dir workspace width length initial work
    BaseHandler e lengths storage slots batchId 6361 3198 batchId.reader releaseBaseSites 4027 4435 ∧
      StepWriter e lengths storage 4027 := by
  intro e
  have linked := verifier_replay
  have entry := env.input.toDequeCaller
  have ctrl : Control e (Cells e lengths storage) :=
    Cells.control entry env.arena env.gap env.endPtr env.stack
  have step : StepWriter e lengths storage 4027 :=
    StepWriter.run (e := e) linked.linked.store push_route push_code linked.control.driver.image
      entry env.stack env.arena env.apart env.gap rfl resident
  have rom : 0x1b3cc ≤ 0x1b078+rodata.length := by decide +kernel
  have base : BaseHandler e lengths storage slots batchId 6361 3198 batchId.reader
      releaseBaseSites 4027 4435 :=
    ⟨ctrl, rfl, linked.control, releaseBaseLinks.reads, linked.linked, linked.access,
      env.stack, env.arena, env.gap, env.endPtr, rom⟩
  exact ⟨base,step⟩

/-- Complete local steps independent of the outstanding handler proofs. -/
theorem Setup.core
    (env : Setup domain v caller pc program workspace slots width initial work)
    (resident : width = 520)
    (meter : MeteredEffects effects) (copy : CopyEffects effects) (push : PushEffects effects)
    (constants : ConstantEffects effects rodata) (negate : NotEffects effects)
    (size : SizeEffects effects program.length) (pair : PairEffects effects)
    (byteOps : ByteEffects effects) (arith : ArithEffects effects)
    (products : ProductEffects effects) (slices : SliceEffects program effects)
    (joinBits : JoinBitsEffects effects) (join : JoinEffects effects) (digits : DigitsEffects effects)
    (reads : ReadEffects effects) (arg : ArgEffects effects) (loads : LoadEffects effects)
    (conversions : PackEffects effects) (reduction : ReductionEffects effects)
    (equal : VerifyEqualEffects effects) :
    let e := releaseMain domain v caller pc owner program dir workspace width length initial work
    OrdinaryCore e (Cells e lengths storage) effects defs ∧
      LinkedBase e (Cells e lengths storage) effects defs releaseBaseSites ∧
      SliceBodies e (Cells e lengths storage) effects defs releaseBaseSites := by
  intro e
  have linked := verifier_replay
  have entry := env.input.toDequeCaller
  obtain ⟨base,step⟩ := env.handlers (owner := owner) (dir := dir) (length := length)
    (lengths := lengths) (storage := storage) resident
  have ctrl : Control e (Cells e lengths storage) := base.ctrl
  have rom : 0x1b3cc ≤ 0x1b078+rodata.length := base.rom
  have write : ValueWriter e lengths storage effects defs 4027 :=
    step.value linked.control entry env.stack env.arena
  have slice : SliceHandler e lengths storage slots effects batchId 6361 3198 batchId.reader
      releaseBaseSites.slice 4423 4268 4027 4435 :=
    ⟨ctrl, rfl, linked.control,
      ⟨⟨slice_entry_code, take_leaf, slice_decode_code, slice_charge_code⟩,
        slice_source_code, slice_range_code, slice_pad_code, slice_bits_code, slice_write_code⟩,
      linked.linked, linked.access, env.stack, env.arena, env.gap, env.endPtr, rom,
      env.input.nonnull, env.programLength, slices, step⟩
  refine ⟨?_, ⟨base.read read_stream_code digits_write_code step reads,
    base.joinBits join_bits_read join_bits_words join_bits_shift_code
      write_uint_code step joinBits,
    base.join (start := 4734) ⟨segment_count, segment_layout, segment_charge, segment_select,
      segment_plural, segment_single⟩ join_code digits_write_code step join,
    base.digits ⟨digits_read_code, digits_charge_code, digits_bits_code,
    digits_write_code⟩ step digits,
    base.reduction ⟨reduction_read, reduction_table, reduction_loop_code, reduction_write_code,
      digits_write_code⟩ step reduction,
    base.equal equal_read_code verify_equal_compare take_leaf env.input.nonnull equal⟩,
    slice.bodies releaseBaseLinks linked.packed⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ctrl.verify linked.control env.stack.toPolicySpace (fun h => h.clean)
    linked.verify meter.verifyPolicy,
    fun kind => ctrl.reserved linked.control env.stack.toPolicySpace (fun h => h.clean)
      meter.reserved kind, ?_⟩
  · intro k pos b sel rest family
    by_cases dst : b.toNat % 16 < 15
    · exact PaidStep.move520 (e := e) (k := k) (defs := defs) (pos := pos)
        (sel := sel) (rest := rest) (lengths := lengths) (storage := storage)
        rfl linked.control linked.move linked.linked linked.access entry
        env.stack env.arena env.gap env.endPtr env.apart copy resident family dst
    have last : b = 0xbf := UInt8.toNat_inj.mp (show b.toNat = 191 by omega)
    subst b
    have bank : PushBody e lengths storage effects defs 6361 4184 :=
      PushBody.run (e := e) rfl rom linked.control linked.linked push_code entry env.stack
        env.arena env.apart env.gap
    exact bank.step ctrl rfl linked.control linked.move linked.linked linked.access
      push_route env.stack env.arena env.gap env.endPtr rom push
  · intro k pos b sel rest family
    exact ctrl.packedNot rfl linked.control linked.move policy_unary_linked linked.linked
      linked.access policy_put_bool env.stack negate write family
  · intro k pos b sel rest family
    exact ctrl.packedSize rfl linked.control linked.move policy_size_linked linked.linked
      linked.access policy_write_word env.stack env.programLength size write family
  · intro k pos b kind l r rest family kinds
    exact ctrl.packedPair rfl linked.control linked.move policy_pair_linked linked.linked
      linked.access env.stack env.arena env.gap env.endPtr rom policy_pair_equal_code
      policy_pair_equal_finish policy_pair_bool_code policy_pair_scan policy_unary_linked.code
      policy_put_bool pair write family kinds
  · intro k pos b kind l r rest family
    exact ctrl.packedBytes rfl linked.control linked.move policy_byte_linked linked.linked
      linked.access env.stack env.arena env.gap env.endPtr rom
      ⟨policy_byte_charge_code, policy_byte_binary, policy_byte_unary⟩ policy_byte_writer_code
      byteOps write family
  · intro k pos b kind l r rest family simple
    exact ctrl.packedArith rfl linked.control linked.move policy_arith_input policy_number_code
      linked.linked linked.access env.stack env.arena env.gap env.endPtr rom policy_arith_result
      arith write family simple
  · intro k pos b kind rest family stream
    rcases stream with rfl | rfl | rfl
    · exact base.arg linked.packed policy_word_route step policy_arg_code arg family
    · exact base.load32 linked.packed policy_word_route step policy_load32_code
        policy_load32_writer policy_arith_result loads family
    exact base.loadCompact linked.packed policy_word_route step policy_load_compact_code
      policy_arith_result loads family
  · intro k pos b sel rest family
    exact base.packCompact linked.packed policy_word_route step policy_pack_read
      policy_pack_compact_code conversions family
  · intro k pos b sel format rest family
    exact base.unpack linked.packed policy_word_route step policy_pack_read policy_unpack_code
      policy_script_decode policy_script_encode policy_write_word conversions family
  · intro k pos b sel format rest family
    exact base.pack linked.packed policy_word_route step policy_pack_read policy_pack_word
      policy_script_encode conversions family
  · intro k pos b kind ops rest family target allowed width
    obtain ⟨high, l, r, c, d, route, shape⟩ := productArgs.decode allowed width
    rw [shape]
    exact ctrl.packedProduct rfl linked.control linked.packed
      ⟨product_entry, product_read, product_number_code, product_mul_code,
        product_accumulate_code, product_write_code⟩
      linked.linked linked.access env.stack env.arena products step family target route
  intro k pos b args rest route family read shape
  have body : ConstantBody e (Cells e lengths storage) effects defs 6361 k pos b args rest := by
    cases shape with
    | special id valid =>
      exact ConstantBody.string (e := e) (defs := defs) (k := k) (pos := pos) (rest := rest)
        (b := b) exec_constant exec_string linked.control entry rfl
        constants write family valid
    | constant tag tail plain =>
      exact ConstantBody.literal (e := e) (defs := defs) (k := k) (pos := pos) (rest := rest)
        (b := b) policy_const_linked linked.linked linked.control entry rfl
        env.input.nonnull env.stack constants write family read (by simpa using plain)
  intro st s a z work' calls cursor w paid
  exact ConstantBody.step body exec_constant entry env.stack route family shape paid

/-- All effects that consult the verifier table share its original contents. -/
structure ServiceSteps (e : Main) (svc : Link.Services)
    (lengths storage : Nat)
    (effects : ReleaseControl.Effects State) (defs : List Routine) : Prop where
  hash : InstalledServices e svc →
    ServiceBaseBody svc e (Cells e lengths storage) effects defs releaseBaseSites 1
  path : InstalledServices e svc →
    ServiceBaseBody svc e (Cells e lengths storage) effects defs releaseBaseSites 7
  chain : InstalledServices e svc →
    ServiceBaseBody svc e (Cells e lengths storage) effects defs releaseBaseSites 14
  sighash : InstalledServices e svc →
    ServiceBaseBody svc e (Cells e lengths storage) effects defs releaseBaseSites 13
  load : InstalledServices e svc → ∀ {k pos b args rest},
    Effect.handles b → ReleaseEffectFields.kind b = some 35 →
    ReleaseEffectFields.frame 35 (args ++ rest) = some (.op args rest) →
    ServiceOrdinaryStep svc e (Cells e lengths storage) effects defs k pos b args rest
  timelock : InstalledServices e svc → ∀ {k pos b kind sel rest},
    Effect.handles b → ReleaseEffectFields.kind b = some kind →
    (kind = 17 ∨ kind = 18 ∨ kind = 28 ∨ kind = 29) →
    OrdinaryStep e (Cells e lengths storage) effects defs k pos b [sel] rest
  signature : InstalledServices e svc → ∀ {k pos} {b l r msg : UInt8} {rest},
    b.toNat/16 = 11 →
    ServiceOrdinaryStep svc e (Cells e lengths storage) effects defs k pos b [36,l,r,msg] rest

variable {svc : Link.Services} {extra : Nat → Prop}

theorem Setup.bankBody
    (env : Setup domain v caller pc program workspace slots width initial work)
    (resident : width = 520) (model : BankEffects effects) :
    BankBody (releaseMain domain v caller pc owner program dir workspace width length initial work)
      lengths storage effects defs 3453 := by
  let e := releaseMain domain v caller pc owner program dir workspace width length initial work
  obtain ⟨base, write⟩ := env.handlers (owner := owner) (dir := dir) (length := length)
    (lengths := lengths) (storage := storage) resident
  have branches : BankBranches e lengths storage 3453 effects defs := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact base.bankIndexed bank_layout bank_age_decode bank_age_store bank_age_word
        bank_age_ordinal bank_age_register bank_cursor_call bank_cursor uleb_leaf env.apart
        (.inl rfl) (base.bankRead bank_layout bank_read bank_write write)
    · exact base.bankPush env.apart bank_layout bank_resident bank_push push_code (.inl rfl)
    · exact base.bankPush env.apart bank_layout bank_resident bank_push push_code (.inr rfl)
    · exact base.bankPop bank_layout bank_pop bank_write write (.inl rfl)
    · exact base.bankPop bank_layout bank_pop bank_write write (.inr rfl)
    · exact base.bankCount bank_layout bank_count bank_write write
    · exact base.bankIndexed bank_layout bank_age_decode bank_age_store bank_age_word
        bank_age_ordinal bank_age_register bank_cursor_call bank_cursor uleb_leaf env.apart
        (.inr rfl) (base.bankReplace env.apart bank_layout bank_edit)
    exact base.bankPushFront env.apart bank_layout bank_edit
  intro k pos b kind bs id age rest st s a z work calls cursor w m _ dst range read paid before initial
  exact base.bankStep verifier_replay.packed bank_layout bank_decode bank_dispatch model branches
    dst range read paid before initial

theorem CallBody.handlers
    (env : Setup domain v caller pc program workspace slots width initial work)
    (resident : width = 520)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (ready : definitionsUsing frame dir = some (.ready defs))
    (meter : MeteredEffects effects) (copy : CopyEffects effects) (push : PushEffects effects)
    (constants : ConstantEffects effects rodata) (negate : NotEffects effects)
    (size : SizeEffects effects program.length) (pair : PairEffects effects)
    (byteOps : ByteEffects effects) (arith : ArithEffects effects)
    (products : ProductEffects effects) (slices : SliceEffects program effects)
    (joinBits : JoinBitsEffects effects) (join : JoinEffects effects) (digits : DigitsEffects effects)
    (reads : ReadEffects effects) (arg : ArgEffects effects) (loads : LoadEffects effects)
    (conversions : PackEffects effects) (reduction : ReductionEffects effects)
    (equal : VerifyEqualEffects effects) (banks : BankEffects effects)
    (steps : ServiceSteps (releaseMain domain v caller pc owner program dir workspace width
      length initial work) svc lengths storage effects defs)
    (installed : InstalledServices (releaseMain domain v caller pc owner program dir workspace width
      length initial work) svc)
    (calls : CallBody svc (releaseMain domain v caller pc owner program dir workspace width
      length initial work) lengths storage effects defs batchId) :
    (releaseMain domain v caller pc owner program dir workspace width length initial work).handlers
      svc effects defs stream fee lengths storage := by
  let e := releaseMain domain v caller pc owner program dir workspace width length initial work
  have linked := verifier_replay
  have entry := env.input.toDequeCaller
  have ctrl : Control e (Cells e lengths storage) :=
    Cells.control entry env.arena env.gap env.endPtr env.stack
  obtain ⟨core, base, sliceBodies⟩ := env.core (owner := owner) (length := length) (defs := defs)
    (lengths := lengths) (storage := storage) (dir := dir)
    resident meter copy push constants negate size pair byteOps arith products slices joinBits join digits reads arg loads
    conversions reduction equal
  refine Cells.handlers ctrl linked.control linked.branch meter ⟨?_, ?_⟩
  · exact fun read => core.step (base.other sliceBodies releaseBaseLinks
      rfl linked.packed entry env.stack (steps.hash installed) (steps.path installed) (steps.chain installed)
      (steps.sighash installed) (steps.load installed) (steps.timelock installed)
      (steps.signature installed)) read
  exact fun read => calls.step (env.bankBody resident banks) rfl linked.control linked.packed linked.guard linked.invoke
    linked.execute entry env.stack env.args decision parsed ready meter.unit read

def RoutineProofs (width : Nat) (program : Bytes) (work : Work) (dir : ReleaseControl.Directory)
    (effects : ReleaseControl.Effects State) :=
  ∀ {domain v caller pc workspace slots initial},
    Setup domain v caller pc program workspace slots width initial work →
    ∀ fee, ReleaseDirectory.parse program = some (dir,fee) →
    ∀ length owner lengths storage defs, definitionsUsing frame dir = some (.ready defs) →
      let e := releaseMain domain v caller pc owner program dir workspace width length initial work
      ∀ {svc}, ServiceSteps e svc lengths storage effects defs → InstalledServices e svc →
        RoutineBody svc e lengths storage effects defs []

theorem RoutineProofs.sources
    (env : Setup domain v caller pc program workspace slots width initial work)
    (resident : width = 520)
    (decision : preflightDecision program work = .inr dir)
    (parsed : ReleaseDirectory.parse program = some (dir,fee))
    (view : StreamView domain v initial origin length pos stream)
    (room : origin + length < 2^64)
    (safe : StreamSafe v workspace width origin length)
    (separate : length ≠ 0 → AwayFromWorkspace workspace slots width origin length)
    (curve : Link.Curve domain initial (v 10+328) (.named 1))
    (cache : SighashCache domain v initial SighashCache.empty)
    (meter : MeteredEffects ((services {host with program}).located dir))
    (copy : CopyEffects ((services {host with program}).located dir))
    (push : PushEffects ((services {host with program}).located dir))
    (constants : ConstantEffects ((services {host with program}).located dir) rodata)
    (negate : NotEffects ((services {host with program}).located dir))
    (size : SizeEffects ((services {host with program}).located dir) program.length)
    (pair : PairEffects ((services {host with program}).located dir))
    (byteOps : ByteEffects ((services {host with program}).located dir))
    (arith : ArithEffects ((services {host with program}).located dir))
    (products : ProductEffects ((services {host with program}).located dir))
    (slices : SliceEffects program ((services {host with program}).located dir))
    (joinBits : JoinBitsEffects ((services {host with program}).located dir))
    (join : JoinEffects ((services {host with program}).located dir))
    (digits : DigitsEffects ((services {host with program}).located dir))
    (reads : ReadEffects ((services {host with program}).located dir))
    (arg : ArgEffects ((services {host with program}).located dir))
    (loads : LoadEffects ((services {host with program}).located dir))
    (conversions : PackEffects ((services {host with program}).located dir))
    (reduction : ReductionEffects ((services {host with program}).located dir))
    (equal : VerifyEqualEffects ((services {host with program}).located dir))
    (banks : BankEffects ((services {host with program}).located dir))
    (steps : ∀ owner lengths storage defs,
      ServiceSteps (releaseMain domain v caller pc owner program dir workspace width length initial work)
        svc lengths storage ((services {host with program}).located dir) defs)
    (installed : ∀ owner storage,
      BankPlan domain v dir (caller 11) program.length dataAddress rodata.length workspace slots width
        owner storage →
      (owner ≠ 0 → extra owner) →
      InstalledServices (releaseMain domain v caller pc owner program dir workspace width length initial work) svc)
    (records : RecordEffects ((services {host with program}).located dir))
    (routines : RoutineProofs width program work dir ((services {host with program}).located dir)) :
    SourceExecution (some svc) extra text domain v caller pc routineScanSite walkStart program dir dataAddress rodata
      (bodyCost work fee) (readLE initial 4 (v 10+24)).toUInt32 workspace slots width length pos initial
      work (ReleaseInterpreter.runWithEffects services ReleaseControl.frame host program stream
        work.remaining.toNat) := by
  apply sourceExecution env.input.toDequeCaller verifier_replay.control.finish decision parsed
    view room safe separate curve cache services host env.arena env.apart env.gap env.capacity
  intro owner lengths storage defs ready _ plan protectedBytes
  have service := steps owner lengths storage defs
  have table := installed owner storage plan protectedBytes
  refine CallBody.handlers env resident decision parsed ready meter copy push constants negate size pair
    byteOps arith products slices joinBits join digits reads arg loads
    conversions reduction equal banks service table ?_
  exact CallBody.ofRoutines
    (e := releaseMain domain v caller pc owner program dir workspace width length initial work)
    (l := batchId) (cursorPC := 3378) (helper := 3331)
    env.input.toDequeCaller env.args env.constantArgs env.arena
    verifier_replay.control batch_writers batch_arguments batch_cursor bank_cursor batch_peek
    verifier_replay.invoke verifier_replay.execute decision parsed ready meter.unit records resident
    (routines env fee parsed length owner lengths storage defs ready service table)

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.WalkBatch.Preflight.Replay
