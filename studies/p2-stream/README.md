# Running RegScript from 64 decoded pages

This experiment runs the large compact Zstd path with **128 KiB of
decoded code**. The normal verifier still receives a contiguous decoded
program. The experiment modifies a private copy of the verifier kernel
and has no machine proof. It leaves the generated C, linked RV64 image
and proof targets alone.

Run `make -C studies/p2-stream check` from the repository root with a
C11 compiler, POSIX threads and the [demo dependencies](../../demo/README.md).
Set `PYTHON` to your Python 3.14 executable if necessary. Only the study
Makefile builds this variant, under `build/p2-stream/`.

## What happens on a spend

1. The caller has already tried raw authentication. Supply the original
   witness with the encoded item, including its selector, and this input’s
   [tick allowance](../../register-script.md#work-accounting). This private
   entry handles decoded programs above 128 KiB only.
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
They cover scalar JOIN, group pops, packed ALU operands, a stale callee,
a skipped call, aliasing, cross-page reads, a malformed directory
reference and a truncated tail after an early success marker.
The Python oracle and fixture generator hold the full
program. They derive ticks from the physical witness and the decoded
header, including a case where the declared budget runs out during the
scan. The public `rs_input_cost` also takes a decoded span. A streaming
node would need to check the header and charge extra weight separately.
This experiment still uses the private kernel’s boolean callbacks, so it
cannot distinguish a host failure from an invalid spend.

## How much does pausing the decoder cost?

Run `make -C studies/p2-stream bench`. The resident path now calls
`rs_verify_spend` with both the physical witness and the decoded program.
It derives its own allowance and checks the replacement tape during
execution. The harness supplies the same allowance to the streaming
kernel and checks that both verifiers return identical receipts.

The table records the [original benchmark](https://github.com/JeremyRubin/regscript/tree/cf46ae2fc9a4d0bce8db8084f39d927dbf99bf22/studies/p2-stream)
before the resident verifier checked the tape. Times are median
microseconds over 21 warm runs on an arm64 Mac with Clang at `-O2`. The linear
program executes a series of 508-byte constants. The skipped program
puts those constants in an untaken branch, so the scan still sees the
whole body but execution skips it.

| Case | Decoded bytes | Item bytes | Resident | Two decodes | Two drains | Streaming |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Linear | 131,073 | 17,088 | 22.8 | 28.8 | 61.3 | 87.2 |
| Skipped | 131,081 | 17,112 | 19.8 | 31.0 | 68.3 | 75.9 |
| Linear | 262,145 | 34,179 | 41.8 | 51.5 | 88.5 | 366.5 |
| Skipped | 262,153 | 34,190 | 36.2 | 52.4 | 94.1 | 233.1 |
| Linear | 3,999,745 | 521,950 | 589.3 | 637.1 | 687.9 | 8,430.8 |
| Skipped | 3,999,753 | 521,952 | 517.5 | 713.9 | 767.2 | 4,671.0 |

Resident timing includes a single decode into a preallocated full
buffer and verification with a fixed tick balance. Streaming includes both passes and
worker startup. The middle columns time two decodes without VM reads,
first directly and then on workers allowed to drain uninterrupted.
All timings use a C byte comparison in place of transaction cryptography.
Encoding and fixture preparation happen before timing.

At almost 4 MB, two uninterrupted worker passes took 0.69 ms on the
linear input, while the streaming verifier took 8.43 ms. The remaining
time includes the VM and repeated handoffs between threads. Timing
varies with thread scheduling. The first 64 pages can arrive together
because no slot is reused. Applying that optimization reduced a separate
256 KiB linear trial from 647 to 394 microseconds. A useful next
experiment would let the calling thread resume the decoder directly.
