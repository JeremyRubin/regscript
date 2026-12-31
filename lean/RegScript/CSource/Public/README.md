# Public verifier entry

[↑ CSource](../README.md)

Start with [Active](Active.lean) for the resident and scheduled public
entries. [ActivePool](ActivePool.lean) compares transaction admission,
authenticated paths, input receipts and the remaining block weight.
Both results assume available workspace. The [physical model](../Physical/README.md)
describes how execution reads the original bytes.

[Release](Release.lean), [Defined](Defined.lean) and [Resident](Resident.lean)
cover the earlier entry and its execution conditions.
