# A reader’s guide to the RegScript proofs

Start with [ReleaseSpend](ReleaseSpend.lean) for the active interpreter
and [the proof boundaries](../PROOF_TRUST.md#extended-instructions)
for coverage. [Headline.lean](Headline.lean) summarizes the active
verifier comparisons. [HeadlineRV64.lean](../HeadlineRV64.lean)
covers the linked verifier built from this checkout.
Each statement includes its assumptions and a short proof citing the
original theorem. To inspect a result in Lean, try

```lean
import RegScript.Headline

#check RegScript.Headline.pooled_receipt
```

## Compare implementations

| Question | Headline statement | Original proof |
| --- | --- | --- |
| Does the linked RV64 verifier match the model? | [rv64_model, rv64_source and rv64_pooled](../HeadlineRV64.lean) | [Sail execution under the ABI and storage contracts](../CheckSailRelease.lean) |
| Does standalone RV64 verification match the source entry? | [rv64_standalone](../HeadlineRV64.lean) | [Standalone execution](../CheckSailStandalone.lean) |
| Does Base match public execution, including failure and counters? | [base_active](ActiveBase.lean) | [Public execution](ReleaseSpend.lean) |
| Does the scheduled source model agree with the specification? | [scheduled_source_eq](Headline.lean) | [Public entry](CSource/Public/Active.lean) |
| Does NanoBase agree with Base for a shared decoder? | [nano_base_eq](Headline.lean) | [Nano verifier](Nano/Verifier.lean) |
| Does the source entry agree with NanoBase? | [source_nano_eq](Headline.lean) | [Physical body](CSource/Public/Active.lean) |
| Do the scalar and packed witness circuits match Base? | [active_circuit_eq](Headline.lean) | [Scalar receipt](Nano/Raw/Active.lean) and [packed evaluation](Nano/Raw/Packed.lean) |
| Does the historical 4HALF bit program return the Base receipt? | [nano_program_eq](Headline.lean) | [Historical 4HALF entry](Nano/Program/Receipt.lean) |
| Do the verifier’s C trees round trip? | [verifier_recovered and verifier_round_trip](Headline.lean) | [Recovery](Verifier/Recovery.lean), [parsing](Verifier/Parsing.lean) and [REDUCE](Verifier/Reduction.lean) |
| Do the compact decoder declarations round trip? | [zstd_round_trip](Headline.lean) | [Recovery](Zstd/Recovery.lean) and [parsing](Zstd/Parser.lean) |

## Follow a spend

| Question | Theorem | What to look for |
| --- | --- | --- |
| Which program did the host authenticate? | [resolve_committed](ReleaseHost.lean) | The same commitment predicate applies to raw and decoded bytes. |
| Does the transaction fit? | [activeTransaction_iff and active_conservation](ScheduledActivePool.lean) | Effective weight debits the block. Each input pays for its own execution. |
| Does the source model settle the same transaction? | [active_transaction](CSource/Public/ActivePool.lean) | The same decoder authenticates the reserve records, sibling paths and executed programs. |
| Can calls cycle? | [call_descends and batch_descends](ReleaseCalls.lean) | Resolved targets inside routines have strictly smaller offsets. |
| Can the verifier stream a batch twice? | [replay_eq](ReleaseBatch.lean) | Compare the execution result and the exact unread suffix. |
| Does the translated body agree on failures too? | [translated_eq](CSourceReleaseBody.lean) | Equality of optional states covers failure and success. |
| Can execution recover the directory charge? | [remaining_after_directory](ReleaseRemaining.lean) | The final balance is bounded even across nested calls. |
| Do all ticks appear on the receipt? | [pooled_receipt](CSourceReleaseAccounting.lean) | Remaining plus spent equals the supplied balance on success. |

The last two results concern different execution models. For the structured
interpreter, read [machine state](ReleaseMachine.lean), [directory parsing](ReleaseDirectory.lean)
and [execution](ReleaseInterpreter/README.md). For the physical verifier,
follow the [public entry](CSource/Public/README.md) into the
[physical body](CSource/Physical/README.md). The [trust review](../PROOF_TRUST.md)
explains which connections to C, compiled code and host services are checked.

## Browse by subject

| Guide | Start here for |
| --- | --- |
| [ReleaseControl](ReleaseControl/README.md) | Shapes of successfully parsed instructions |
| [ReleaseBatch](ReleaseBatch/README.md) | Progress of the batch parser |
| [ReleaseInterpreter](ReleaseInterpreter/README.md) | Initial banks and execution entry |
| [Verifier](Verifier/README.md) | Programs, generated C and syntax tree agreement |
| [CSource](CSource/README.md) | Execution of source operations, memory and workspace |
| [Zstd](Zstd/README.md) | Compact program decoding |
| [RV](RV/README.md) | RV64 routines and linked images |
| [Nano](Nano/README.md) | Circuit representations and verifier execution |

## Check the scope

[Release.lean](Release.lean) selects the default build. Some modules in
these directories belong to [other build groups](../proof-roots.toml),
including experiments and historical results. Use the
[build guide](../README.md) to reproduce the checks.
