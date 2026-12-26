# Running RegScript from 64 decoded pages

This experiment runs the large compact Zstd path with **128 KiB of
decoded code**. The normal verifier still receives a contiguous decoded
program. Its generated C, linked RV64 image and proof targets are
unchanged. The experimental executable has no machine proof.

Run `make -C studies/p2-stream check` from the repository root with a
C11 compiler, POSIX threads and the [demo dependencies](../../demo/README.md).
Set `PYTHON` to your Python 3.14 executable if necessary. Only the study
Makefile builds this variant, under `build/p2-stream/`.

## What happens on a spend

1. The caller has already tried raw authentication and reserved a
   transaction budget. Supply the original witness with the encoded
   item, including its selector, and the available ticks. This entry
   handles decoded programs above 128 KiB only.
2. The first pass scans the directory and instruction structure. A
   callback on the decoder thread feeds each page in order into the
   host’s tentative leaf hash. The cursor drains even after an early
   success marker. The verifier waits for complete decoding and host
   authorization before accepting or starting execution.
3. On ordinary execution, a second pass starts with fresh slots on the
   same immutable item. Requests for a later page advance the decoder.
   Earlier pages are readable only while they own their slots. A slice
   crossing a page boundary copies its first part before requesting the
   next page, which might reuse the same slot.
4. The cursor drains and joins on exit. Failed reads, decoding errors
   and authorization failures clear the receipt and the available ticks.

The [cursor](cursor.c) uses 64 slots plus the Zstd workspace, slot
owners and synchronization state. Together these occupy 140,616 bytes
on the tested arm64 Mac. Only one cursor is live at a time. The worker
stack, encoded input, VM workspace, host state and bounded scratch for
one code operand and a curve descriptor are additional. The test host
computes signature digests from the authenticated leaf hash.

## Scope and checks

[The build script](specialize.py) adapts private copies of the current
C files at the reader, scan and execution boundaries. It checks that
each replacement has a single match. Code ranges and return positions
use offsets. Witness data stays resident. The script is a development
aid and needs review when the release reader changes.

[The differential tests](check.py) compare acceptance, receipts, the
remaining budget and signature digests against the scheduled Python VM.
They include a stale callee, a skipped call, aliasing, cross-page reads,
a malformed directory reference and a truncated tail after an early
success marker. The Python oracle and fixture generator hold the full
program. The release transaction reservation API also still takes decoded
spans. A complete streaming node would need to handle admission separately.
