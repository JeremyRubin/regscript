# One circuit, two ways to spend a branch

Imagine six independent choices. Each writes a byte to a different
register. At the end, the program checks all six bytes. How many
copies of that final check should a circuit contain?

If the compiler remembers a separate state for every combination of
answers, it reaches the check 64 times. We tried this in the
[Lean examples](../lean/RegScript/Nano/Symbolic/Checks.lean).
The exported schedule had 5,013 word operations.

## Keep the choice on a wire

For each byte that differs between the two states, a multiplexer
selects the value to carry forward. Unchanged bytes keep their wires.
The compiler can now emit the final check once. The same example takes
210 word operations. Six conditional bank writes with different tick
charges went from 8,591 to 1,156. These counts measure word operations.
A wide addition and a one-bit AND each count as one.

Sometimes the choice changes the length of the unread stream. Which
byte does the next read see? Our symbolic compiler can keep both
continuations in this case. A string of incompatible choices can still
grow exponentially. Limiting the number of rows at export comes too
late to bound the memory spent building the expression.

## Give each arm a time slot

There's another way to keep the witness out of the wiring. Start from
the existing NanoBase bit program. Give each operation a public clock
slot and put both arms in the schedule. Here's a four-clock example.

| Clock | Operation | Input bit 1 | Input bit 0 |
|---|---|---|---|
| 0 | Test bit 0 | Continue | Inhibit two clocks |
| 1 | Clear bit 0 | Write 0 | Ignore |
| 2 | Skip one clock | Inhibit one clock | Ignore |
| 3 | Reject | Ignore | Reject |

The first arm overwrites the very bit that chose it. Testing that bit
again at clock 3 would reject both inputs. The delay counter remembers
the decision. While it counts down, even a skip instruction has no effect.

An arm pair costs the sum of the two lengths plus two controller clocks.
The next instruction appears once. A repeat reuses the body by taking
the address modulo its length. A million repetitions of our four-NAND
XOR take four million clocks. Computing that count needs only the body
length and repeat count.

## What does the proof buy us?

[CPU.unroll_eq](../lean/RegScript/Nano/CPU/Transition.lean) says that
wiring together copies of the same transition gives the NanoBase result
for every input assignment. A sequential implementation could reuse
the transition each clock. It would also need storage and a way to
supply the public instruction and operand addresses.

For the [closed spend verifier](../lean/RegScript/Nano/CPU/Release.lean),
the transaction and presentation shapes fix the schedule. Values arrive
through input pins. The clocked interpreter agrees with all seven Base
receipt fields for the three-item witness and its optional annex.

Choose this backend up front if symbolic expansion is the concern.
One RegScript instruction can take many NanoBase clocks. The full
verifier is large, and we haven't timed a complete spend on this model.
The [Lean guide](../lean/README.md#clock-a-nanobase-program) gives the
entry points and checks.
