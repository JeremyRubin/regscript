import RegScript.ExecutionBody
import RegScript.ExecutionActive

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

-- Fetching the last operand evicts page zero before the self-read.
-- Slot one instead leaves the source available.
private def backward := ExecutionReads.fetch (boundary-3) 4 0x30 []
  (.ordinary (.op [0x8f,0,5] []))
#guard backward (PageRead.span ⟨#[0]⟩ (boundary+1)) 0 == none
#guard backward (PageRead.span ⟨#[1]⟩ (boundary+1)) 0 == some ((),64)

-- A forward PROGRAM read reaches page 64 before the next instruction
-- on page zero. The indexed form reaches it only at ordinal one.
private def forward (kind : UInt8) (fields : Bytes) (ords : List Nat) : ExecutionReads.Run Unit := do
  ExecutionReads.fetch 1 6 0xb0 ords (.ordinary (.op (kind::fields) []))
  ExecutionReads.read 7 2
#guard let watch := PageRead.span ⟨#[0]⟩ (boundary+1)
  forward 0x16 [8,0,0,1] [] watch 0 == none &&
  forward 0x17 [7,255,252,1] [0,1] watch 0 == some ((),63) &&
  forward 0x17 [7,255,252,1] [1,0] watch 0 == none &&
  forward 0 [0x8f,0,1,1] [] watch 0 == some ((),0)

private def host : ReleaseMachine.Host where
  program := []
  context := ⟨id, id, id, fun _ _ _ _ => false, fun _ _ => none, 0, 0, 0⟩
  schnorr := fun _ _ _ _ => none

private def context : Extensions.TxGet.Context :=
  let tx : Host.Tx := ⟨2, 0, [⟨Vector.replicate 32 0, 0, ⟨1, [0x51]⟩, 0⟩], []⟩
  ⟨tx, ⟨0, by decide⟩, false, fun _ => none⟩

-- The framed handler starts after the one-tick dispatch charge.
private def product (head : UInt8) (args : Bytes) (ticks : Nat) : Option ReleaseMachine.State :=
  ReleaseMachine.sourceOrdinary host [] 0 head args
    { registers := fun r => if r.val = 0 then List.replicate 8 255 else []
      remaining := ticks
      banks := [⟨⟨8,2,false⟩,[]⟩] }

-- Both additions carry. The original r0 is used three times before
-- either destination is written.
#guard (product 0xb0 [12,1,0,0x11,0,0] 2).any fun s =>
  s.remaining == 0 && s.registers 0 == ReleaseWords.word (2^64-3) &&
    s.registers 1 == ReleaseWords.word 2
#guard (product 0xb0 [12,1,0,0x11,0,0] 1).isNone
#guard (product 0xb0 [12,16,0,0x11,0,0] 2).isNone
#guard (product 0xb0 [12,1,0,0x11,0,1] 2).isNone
#guard (product 0xb0 [12,1,0,0,0,0] 2).any fun s =>
  s.registers 0 == List.replicate 8 255 && s.registers 1 == List.replicate 8 255
#guard (product 0xb0 [0xb0,0,0x12] 1).any fun s =>
  s.remaining == 0 && s.registers 0 == ReleaseWords.word (2^64-2)
#guard (product 0xbf [0xbf,0,0x12] 1).any fun s =>
  s.banks.map (·.values) == [[ReleaseWords.word 1,ReleaseWords.word (2^64-2)]]

-- Fill unused routine bodies with JOINs. Leave room for a final
-- two-byte instruction even when the requested length is 1 mod 66.
private def padding (n : Nat) : Bytes :=
  let k := (n-2)/66
  let join := fun count : Nat => [0x60,count.toUInt8] ++ List.replicate count 0x11
  let rest := n-66*k
  (List.replicate k (join 64)).flatten ++
    (if rest=67 then [0x60,1,0x11] ++ join 62 else join (rest-2))

/-- The ten-byte directory puts routine 0 and its zero-arity alias 1 on page 0.
Routine 3 starts on page 1. Padding routines 2 and 4 place main at
the desired address. -/
private def program (base : Nat) (main : Bytes) : Bytes :=
  let n := base-2051
  let descriptor := 16*n
  let sizes : Bytes := [40,49,0,0xb0,0xfe,1,48,(128+descriptor%128).toUInt8,
    (128+descriptor/128%128).toUInt8,(descriptor/16384).toUInt8]
  sizes ++ [0x60,1,0x11] ++ padding 2035 ++ [0x61,1,0x11] ++ padding n ++ main

private def run (slot : UInt8) (base : Nat) (main : Bytes) (stream : Bytes := []) :
    Option (Nat × Nat) := do
  let code := program base main
  guard (code.length = base+main.length)
  let watch := PageRead.span ⟨#[slot]⟩ code.length
  let (s,f) ← ExecutionReads.activeBody context host code stream 1000000 watch 0
  return (s.dispatched, f)

-- The host supplies no program bytes. Main and callees must both see
-- the full leaf, including its directory.
private def output (code : Bytes) (ticks : Nat := 100) : Option Bytes :=
  (Extensions.run context host code [] ticks).map fun s => s.registers 0

-- Neither product can consume a partial selector list. The scanner
-- skips all selectors, including bytes that would be markers as headers.
example (d : Directory) (mode : Option Nat) :
    scan d mode [0xbf,0xb0] = .invalid := by rfl
example (d : Directory) (mode : Option Nat) :
    scan d mode [0xb0,12,1,0x12,0x13,0x14] = .invalid := by rfl
example (d : Directory) (mode : Option Nat) :
    scan d mode [0xbf,0xbf,0xff,0x80,0xb0,12,16,0xff,0xff,0xff,0xff] =
      .code [.atom 0 (.ordinary 0xbf [0xbf,0xff,0x80]),
        .atom 4 (.ordinary 0xb0 [12,16,0xff,0xff,0xff,0xff])] := by rfl

#guard output [0,0xb0,0xb1,0x12,0x13] 2 == some (ReleaseWords.word 6)
#guard output [0,0xb0,0xb1,0x12,0x13] 1 == none
#guard output [0,0xb0,12,1,0x12,0x13,0x14,0x15] 3 == some (ReleaseWords.word 15)
#guard output [0,0xb0,12,1,0x12,0x13,0x14,0x15] 2 == none
#guard output [0,0xb0,12,16,0x12,0x13,0x14,0x15] == none
#guard output [0,0xb0,12,16,0x12,0x13,0x14,0x15,0xff] == some []

-- The directory is paid and all spans must fit before a routine marker
-- can skip malformed trailing code. Earlier scan errors still reject.
#guard output [16,16,16,0xf0,0xb0,0xb0] 2 == some []
#guard output [16,16,16,0xf0,0xb0,0xb0] 1 == none
#guard output [16,16,16,0xb0,0xf0,0xb0] 2 == none
#guard output [16,16,48,0xf0,0xb0] 2 == none
#guard output [8,48,0x20,255,6,0xb0] 1 == none
#guard output [8,48,0x20,255,7,0xb0] 1 == some []
#guard output [8,48,0x20,1,0xf0,0xb0] 1 == none

-- REDUCE needs both selectors and the entire flag byte. The last
-- assigned mode still requires execution, including its source checks.
#guard output [0,0xa0,0xff,0xff] == none
#guard output [0,0xa0,0xff,0xff,0x2f,0xb0] == none
#guard output [0,0xa0,0xff,0xff,0x30,0xb0] 0 == some []
#guard output [8,64,0xa0,0xff,0xff,0xff,0xb0] 1 == some []
#guard output [8,48,0xa0,0xff,0xff,0xff] 1 == none

-- Literal bytes are opaque. The next offset counts the complete field.
example (d : Directory) (definition : Option Nat) :
    scan d definition [0x20,3,0x21,255,7,0x2b,255,0] =
      .code [.atom 0 (.ordinary 0x20 [3,0x21,255,7]), .atom 5 (.ordinary 0x2b [255,0])] := by rfl

example (d : Directory) :
    scan d none [0x20,0,0x2f,255,253,253,0,0x20] = .success := by rfl

example (d : Directory) :
    scan d none [0x20,0,0x2f,255,253,3,0] = .invalid := by rfl

set_option maxRecDepth 4096 in
example (d : Directory) :
    scan d none ([0x20,253,8,2] ++ List.replicate 520 0 ++ [0x21,0]) =
      .code [.atom 0 (.ordinary 0x20 ([253,8,2] ++ List.replicate 520 0)),
        .atom 524 (.ordinary 0x21 [0])] := by rfl

-- Dispatch costs one tick. Each started eight-byte unit costs one more.
#guard output [0,0x20,0] 1 == some []
#guard output [0,0x20,3,0x21,255,7] 2 == some [0x21,255,7]
#guard output [0,0x20,3,0x21,255,7] 1 == none
#guard output [0,0x20,255,0] 5 == some (Hash.sha256 "TapLeaf".toUTF8.data.toList)
#guard output [0,0x20,255,0] 4 == none
#guard output [8,48,0x20,255,1,0x5c,0] 7 == some (Hash.sha256 "TapBranch".toUTF8.data.toList)
#guard output [8,48,0x20,255,1,0x5c,0] 6 == none
#guard output [0,0x20,255,2] 5 == some (Hash.sha256 "TapSighash".toUTF8.data.toList)
#guard output [0,0x20,255,3] 5 == some (Hash.sha256 "TapTweak".toUTF8.data.toList)
#guard output [0,0x20,255,4] 5 == some (Hash.sha256 "BIP0340/challenge".toUTF8.data.toList)
#guard output [0,0x20,255,5] 5 == some (Hash.sha256 "RegisterScript/BIP340SCHNORR/expand".toUTF8.data.toList)
#guard output [0,0x20,255,6] 5 == some (0 :: 30 :: "Bitcoin/P2MR/SLH-DSA-SHA2-128s".toUTF8.data.toList)
#guard output [0,0x20,255,6] 4 == none
#guard output ([0,0x20,252] ++ List.replicate 252 42) 33 == some (List.replicate 252 42)
#guard output ([0,0x20,253,253,0] ++ List.replicate 253 42) 33 == some (List.replicate 253 42)
#guard output ([0,0x20,253,252,0] ++ List.replicate 252 42) == none
#guard output ([0,0x20,253,8,2] ++ List.replicate 520 42) 66 == some (List.replicate 520 42)
#guard output ([0,0x20,253,8,2] ++ List.replicate 520 42) 65 == none
#guard output ([0,0x20,253,9,2] ++ List.replicate 521 42) 1000 == none

#guard output [0,0x30,0x8f,0,5] 2 == some [0,0x30,0x8f,0,5]
#guard output [0,0x30,0x8f,0,5] 1 == none
#guard output [0,0x30,0x8f,1,5] == none
#guard output [8,64,0x30,0x8f,0,8,0x5c,0] == some [8,64,0x30,0x8f,0,8,0x5c,0]
#guard output [0,0x30,0xcf,0,1] == none
#guard output [0,0x50,1,4,0x30,0xcf,0,1] == some [0x50]
#guard output [0,0x30,0x8f,1,1,0x30,0,0,4] == some [3]
#guard output [0,0x30,0x8f,1,1,0x30,0x10,0,4] == some [0,3]
#guard output [0,0x30,0x8f,1,1,0xb0,0,0,0,4,3] == some [0,0,3]

private def longLeaf := [8,128,32] ++ padding 256 ++ [0xb0,0x16,0,4,0,2]
#guard output longLeaf == some ((longLeaf.drop 256).take 2)

-- Both byte ranges fit in the leaf. Only 520 fits the destination.
private def wideLeaf (lo : UInt8) : Bytes :=
  [8,128,65] ++ padding 520 ++ [0xb0,0x16,0,0,2,lo]
#guard output (wideLeaf 8) 1000 == some ((wideLeaf 8).take 520)
#guard output (wideLeaf 9) 1000 == none

#guard run 0 boundary [0x30,0x8f,0,5] == none
#guard run 1 boundary [0x30,0x8f,0,5] == some (1,64)

-- The witness selects the call to alias 1. The same schedule
-- accepts the skipped arm and rejects a call to an overwritten page.
private def branch : Bytes := [0,8,0x53,0,2,0,0x5c,1]
#guard run 0 boundary branch (List.replicate 8 0) == some (2, 64)
#guard run 0 boundary branch (List.replicate 8 1) == none
#guard run 1 boundary branch (List.replicate 8 1) == some (4, 64)
#guard run 1 boundary branch (List.replicate 7 0 ++ [0x80]) == some (4, 64)
#guard run 1 boundary ([0,1] ++ branch.drop 2) [1] == none

-- Structural SUCCESS performs no execution reads.
#guard run 0 boundary [0xf0] == some (0, 0)

-- The marker must stand at the next instruction boundary. A marker
-- inside an offset cannot bypass minimality or a truncated operand.
#guard run 0 boundary [0x30,0x8f,0xf0,5,0xf0] == some (0, 0)
#guard run 0 boundary [0x30,0x90,0xf0,2,0xf0] == none
#guard run 0 boundary [0xb0,0,0x10,0xf0,0,1,0xf0] == some (0, 0)
#guard run 0 boundary [0xb0,0,0,0xf0,0,1,0xf0] == none
#guard run 0 boundary [0xb0,0x16,0,4,2,8,0xf0] == some (0, 0)
#guard run 0 boundary [0xb0,0x17,0,0,0x15,0xf0,0xf0] == some (0, 0)
#guard run 0 boundary [0xb0,0x16,0,3,0xfc,255,0xf0] == none
#guard run 0 boundary [0xb0,0x17,0,0,0xf0] == none

-- REPEAT's body straddles the eviction. Only the second iteration
-- would read the evicted first byte.
private def repeatBody (last : UInt8) : Bytes := [0x50,last,3,0x61,1,0x11]
#guard run 63 (boundary-4) (repeatBody 0) == some (2, 64)
#guard run 63 (boundary-4) (repeatBody 1) == none
#guard run 0 (boundary-4) (repeatBody 1) == some (3, 64)

-- REPEAT visits a BATCH with two zero-arity records. The first
-- call uses page 0 just before the second record evicts it.
private def batch (last : UInt8) : Bytes := [0x50,last,4,0x5d,1,3,0xff]
#guard run 0 (boundary-5) (batch 0) == some (6, 64)
#guard run 0 (boundary-5) (batch 1) == none
#guard run 63 (boundary-5) (batch 1) == none

-- Move BATCH to page 64. The REPEAT header on page 63 is read
-- once, so revisiting the records needs no expired bytes.
#guard run 63 (boundary-3) (batch 1) == some (11, 64)

-- A record with one literal argument must finish reading the argument
-- on page 64 before invoking routine 0.
private def literalRecord : Bytes := [0x5d,0,0,1,42,0xff]
#guard run 0 (boundary-4) literalRecord == none
#guard run 1 (boundary-4) literalRecord == some (3, 64)

-- TXGET VERSION executes before the call to alias 1 on page 0. Replacing
-- that page prevents the call. An unassigned selector ends preflight
-- before either instruction can issue a logical page read.
private def active (slot selector : UInt8) : Option (Nat × Bytes) := do
  let code := program boundary [0xb1,0x30,selector,0x5c,1]
  let s ← ExecutionReads.activeRun context (some ⟨#[slot]⟩) host code [] 1000000
  return (s.dispatched, s.registers 1)

#guard active 0 0 == none
#guard active 1 0 == some (3, Host.le 4 2)
#guard active 1 13 == some (3, Host.le 8 1)
#guard active 1 14 == some (3, Host.le 8 1)
#guard active 0 15 == some (0, [])

end RegScript.ExecutionExamples
