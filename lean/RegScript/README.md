# A reader’s guide to the RegScript proofs

Start with [Headline.lean](Headline.lean) for eight results about a spend.
Each statement includes its assumptions and a short proof citing the
original theorem. To inspect a result in Lean, try

```lean
import RegScript.Headline

#check RegScript.Headline.pooled_receipt
```

## Follow a spend

| Question | Theorem | What to look for |
| --- | --- | --- |
| Which program did the host authenticate? | [resolve_committed](ReleaseHost.lean) | The same commitment predicate applies to raw and decoded bytes. |
| Does the transaction fit? | [reserve_eq](Admission.lean) | Both the starting balance and the sum of reservations matter. |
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
