import RegScript.ExecutionBody
import RegScript.ZstdPageRead

/-! Exercise the full declared execution body, including directory
parsing and scans. None of these programs asks for host services. -/
namespace RegScript.ExecutionExamples

open ReleaseControl
open Zstd

private def boundary := 64 * 2048

-- A forward jump installs all intervening pages. The packed choices
-- replace slots 1,2,3,4. Slot 0 survives and slot 1 expires at page 63.
#guard let watch := PageRead.span ⟨#[0x81,0x30,0x10]⟩ (68*2048)
  (watch 0 (67*2048) 1 >>= fun f => watch f 0 1) == some 67 &&
  (watch 0 (67*2048) 1 >>= fun f => watch f 2048 1) == none

-- The last byte of page 63 is consumed before page 64 overwrites
-- its slot. Reading the same field a second time is impossible.
#guard let watch := PageRead.span ⟨#[63]⟩ (boundary+1)
  watch 0 (boundary-1) 2 == some 64 &&
  watch 64 (boundary-1) 2 == none &&
  watch 64 (boundary-1) 0 == some 64 &&
  watch 0 boundary 2 == none

private def host : ReleaseMachine.Host where
  context := ⟨id, id, id, fun _ _ _ _ => false, fun _ _ => none, 0, 0, 0⟩
  schnorr := fun _ _ _ _ => none
  mainSize := 0
  siteAt := fun _ _ => none

private def literal (n : Nat) : Bytes :=
  [0xb0,0,253,n.toUInt8,(n/256).toUInt8] ++ List.replicate n 0

-- Make large uncalled routines out of valid CONST instructions.
private def padding (n : Nat) : Bytes :=
  (List.replicate (n/512) (literal 507)).flatten ++ literal (n%512-5)

/-- The ten-byte directory puts routine 0 and its alias 1 on page 0.
Routine 3 starts on page 1. Padding routines 2 and 4 place main at
the desired address. -/
private def program (base : Nat) (main : Bytes) : Bytes :=
  let n := base-2051
  let sizes : Bytes := [0,5,3,0,0xf3,15,3,(128+n%128).toUInt8,
    (128+n/128%128).toUInt8,(n/16384).toUInt8]
  sizes ++ [0xb0,0,0] ++ padding 2035 ++ [0xb1,0,0] ++ padding n ++ main

private def run (slot : UInt8) (base : Nat) (main : Bytes) (stream : Bytes := []) :
    Option (Nat × Nat) := do
  let code := program base main
  guard (code.length = base+main.length)
  let watch := PageRead.span ⟨#[slot]⟩ code.length
  let (s,f) ← ExecutionReads.body host code stream 1000000 watch 0
  return (s.dispatched, f)

-- The witness selects the call to alias 1. The same schedule
-- accepts the skipped arm and rejects a call to an overwritten page.
private def branch : Bytes := [0xb0,1,0xb0,0x14,0,3,0,0xb0,0x3f,1]
#guard run 0 boundary branch [0] == some (2, 64)
#guard run 0 boundary branch [1,1] == none
#guard run 1 boundary branch [1,1] == some (4, 64)

-- Structural SUCCESS performs no execution reads.
#guard run 0 boundary [0xf0] == some (0, 0)

-- REPEAT's body straddles the eviction. Only the second iteration
-- would read the evicted first byte.
private def repeatBody (last : UInt8) : Bytes := [0x50,last,3,0xb1,0,0]
#guard run 63 (boundary-4) (repeatBody 0) == some (2, 64)
#guard run 63 (boundary-4) (repeatBody 1) == none
#guard run 0 (boundary-4) (repeatBody 1) == some (3, 64)

-- BATCH has two zero-arity records. Each call happens before the
-- next record. At boundary-11 the first call needs page 0 just before
-- the second record evicts it. A second visit must reread record 0.
private def batch (last : UInt8) : Bytes := [0xb0,0x3e,last,2,0,0,0,0,0,0,0,3]
#guard run 0 (boundary-11) (batch 0) == some (5, 64)
#guard run 0 (boundary-11) (batch 1) == none
#guard run 63 (boundary-11) (batch 1) == none

-- Move both records into page 64. The header on page 63 is read
-- once, so revisiting the records needs no expired bytes.
#guard run 63 (boundary-10) (batch 1) == some (9, 64)

-- A record with one literal argument must finish reading the argument
-- on page 64 before invoking routine 0.
private def literalRecord : Bytes := [0xb0,0x3e,0,4,1,0,0,0,0,0,0,0,1,42]
#guard run 0 (boundary-13) literalRecord == none
#guard run 1 (boundary-13) literalRecord == some (3, 64)

end RegScript.ExecutionExamples
