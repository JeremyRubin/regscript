import RegScript.ReleaseHost
import RegScript.Extensions.Instructions
import RegScript.Schnorr

/-! Execute one authenticated declared-bank input against its own
admitted tick balance. The host uses its authenticated decoded leaf for
SIGHASH and its original physical witness for admission. -/
namespace RegScript.ReleaseHost

def contextUsing (sha : Bytes → Bytes) (tx : Host.Tx) (idx : UInt32) (input : Host.Input) (e : Envelope) : VM.Context :=
  { sha256 := sha, sha1 := Hash.sha1, ripemd160 := Hash.ripemd160
    schnorr := VM.Schnorr.verify sha
    sighash := Host.sighash sha tx idx e.leaf e.annex
    lockTime := tx.lockTime, sequence := input.sequence, version := tx.version.toNat }

abbrev context := contextUsing Hash.sha256

open Extensions

/-- The validated transaction, current index and annex are shared with
SIGHASH. The host supplies the selected paths from that same transaction. -/
def execute (tx : Host.Tx) (idx : UInt32) (e : ReleaseHost.Envelope)
    (paths : Fin tx.inputs.length → Option TxGet.AuthenticatedPath) (ticks : Nat) :
    Option ReleaseMachine.State := do
  if h : idx.toNat < tx.inputs.length then
    let input := tx.inputs[idx.toNat]
    let ctx := ReleaseHost.context tx idx input e
    let entry := Compute.entry e.program.length
    guard (entry ≤ ticks)
    let host : ReleaseMachine.Host := {
      context := ctx, program := e.program, schnorr := fun d pk sig msg => some (ctx.schnorr d pk sig msg) }
    Extensions.run ⟨tx, ⟨idx.toNat,h⟩, e.annex.isSome, paths⟩ host e.program e.stream (ticks-entry)
  else none

end RegScript.ReleaseHost

namespace RegScript.Extensions
open ReleaseMachine

private def testTx : Host.Tx :=
  ⟨2, 0, [⟨Vector.replicate 32 0, 7, ⟨1000, [0x51]⟩, 0xfffffffd⟩],
    [⟨258, [0x51, 0x00]⟩, ⟨300, List.replicate 520 1⟩]⟩

private def selected : TxGet.AuthenticatedPath :=
  ⟨Vector.replicate 32 2, [List.replicate 32 1, List.replicate 32 255], by simp, by decide⟩

private def spend (program : Bytes) (ticks : Nat := 100) (witness : Bytes := []) : Option State :=
  let env : ReleaseHost.Envelope := ⟨program, witness, selected.leaf.toArray.toList, none, 0, none⟩
  ReleaseHost.execute testTx 0 env (fun _ => some selected) ticks

-- OUTPUT_AMOUNT is already a numeric word. Add one satoshi in place.
#guard (spend [0, 0xd0, 0x4b, 0x10, 0x80, 0, 0x11]).map (fun s => s.registers 0) ==
  some [3, 1, 0, 0, 0, 0, 0, 0]

-- A 520-byte script takes one dispatch after the entry tick.
#guard (spend [0, 0xd0, 0x4c, 0x11] 2).map (fun s =>
    (s.registers 0, s.remaining, s.dispatched)) == some (List.replicate 520 1, 0, 1)
#guard (spend [0, 0xd0, 0x4c, 0x11] 1).isNone

-- Unary scalar JOIN copies a full register for one dispatch. Invalid
-- selectors still fail, and a framed selector pays for the whole vector.
#guard (spend [0, 0xd0, 0x4c, 0x11, 0x61, 1, 0] 3).map (fun s =>
    (s.registers 1, s.remaining, s.dispatched)) == some (List.replicate 520 1, 0, 2)
#guard (spend [0, 0x60, 1, 0x0f]).isNone
#guard (spend [0, 0x60, 0x81, 0x11] 2).isNone

-- Split a4 into two nibbles and sum their distances from 15. The
-- packed JOIN_BITS produces 0x0110, and little-endian PACK preserves
-- the leading bit selected by an eight-byte padded bit slice.
private def packedFields : Bytes :=
  [0, 0, 1, 0x91, 0x62, 11, 0xa2, 0x81, 0x78, 0x43, 0x91, 2, 8,
   0xd4, 0xc3, 0x35, 0x0f, 0, 0xd6, 0xa5, 0xd7, 0x66]
#guard (spend packedFields 100 [0xa4]).map (fun s =>
    (s.dispatched, s.registers 1, s.registers 4, s.registers 7)) ==
      some (8, [10,4], [16,1], [1])

-- The compact spellings must work. A longer spelling of the same
-- instruction fails on execution but remains skippable in a dead arm.
private def compactForms : List (Bytes × Bytes) :=
  [([0x30,0x0f,0], [0x30,0x30,0,1]),
   ([0x90,0x62,0], [0x90,0,0,0]),
   ([0xa0,0x80,0], [0xa0,0,0,0]),
   ([0xd0,0xc0], [0xd0,0xcf,0]),
   ([0xe0,0x80,0x10,0,0], [0xe0,0,0x10,0,0,0]),
   ([0x70,0x80,0,0,0], [0x70,0,0,0,0,0])]
#guard compactForms.all fun (compact,expanded) =>
  let init : Bytes := [0,0x20,1,0]
  (spend (init ++ compact)).isSome && (spend (init ++ expanded)).isNone &&
    (spend (init ++ [0x53,0x11,0,expanded.length.toUInt8] ++ expanded)).map
      State.dispatched == some 2

-- A partial boolean group has ordinary framing but invalid low bits.
#guard (spend [0, 0x80, 0x52, 0x11]).isNone
#guard (spend [0, 0x53, 0x11, 0, 3, 0x80, 0x52, 0x11]).map State.dispatched == some 1

-- SPENDING_TOTAL and TX_FEE have no index. Their difference equals
-- both outputs combined, with exactly three execution ticks.
private def recoverOutputs : Bytes := [0, 0xd0, 0x4d, 0xd1, 0x4e, 0x82, 0, 0x21]
#guard (spend recoverOutputs 4).map (fun s =>
    (s.registers 0, s.registers 1, s.registers 2, s.remaining, s.dispatched)) ==
      some (Host.le 8 1000, Host.le 8 442, Host.le 8 558, 0, 3)
#guard (spend recoverOutputs 3).isNone

-- TXGET, LOADPATH, COUNT, PATH TAPBRANCH, then reload and trim the bank.
private def foldPath : Bytes :=
  [1, 32, 128, 1, 0xd0, 0x46, 0x10, 0xcf, 0, 0x10, 0xb1, 0x90,
   0xb2, 0x32, 0, 0, 1, 0xcf, 0, 0x10, 0x5f, 0, 0x10, 0x10, 0x5f, 0x80, 0xb3, 0x90]

#guard (spend foldPath 39).map (fun s =>
    (s.remaining, s.dispatched, s.hashCalls, s.hashBlocks, s.registers 1, s.registers 2,
     s.registers 3)) == some (0, 8, 2, 6, ReleaseWords.word 2,
    VM.bigEndian 0xec8334cc23395f82c5bfabdc4d439911a67d923420c6d0478e954a8075e393c0 32,
    ReleaseWords.word 0)
#guard (spend foldPath 38).isNone

-- Stream 1024 zeros from IV, then finalize using the updated r0.
private def longHash : Bytes :=
  [0, 0x10, 0, 5, 0x20, 0x21, 0x21, 0x21, 0x21, 0x11, 31, 2, 0x80, 0x10]

#guard (spend longHash 27).map (fun s =>
    (s.remaining, s.dispatched, s.hashBlocks, s.registers 1)) == some (0, 2, 17,
    VM.bigEndian 0xc55b90509b8cb9bac53fbdddfc93d4e572685c509f1218423c43a5d6013bbd48 32)
#guard (spend longHash 26).isNone

-- TXGET pushes two leaf hashes. The grouped pop feeds the TapBranch state.
private def tagged : Bytes :=
  [0, 0xd0, 0x3a, 0xdf, 0x46, 0x10, 0xdf, 0x46, 0x10, 0x11, 31, 2, 0x80, 0x81]

#guard (spend tagged 11).map (fun s =>
    (s.remaining, s.hashBlocks, s.registers 1)) == some (0, 2,
    VM.bigEndian 0xf56b1ce9dd5a4ce442b0bfb2a78757ec51b4be11f71daa56dd9ccb5a9f038c5d 32)
#guard (spend tagged 10).isNone

-- Indexed reads inside a loop and a called routine use the same transaction.
#guard (spend [0, 0x50, 1, 3, 0xd1, 0x4b, 0x30] 5).map (fun s =>
    (s.registers 1, s.remaining)) == some (Host.le 8 300, 0)
#guard (spend [8, 0x30, 0xd1, 0x4b, 0x10, 0x5c, 0] 4).map (fun s =>
    (s.registers 1, s.remaining)) == some (Host.le 8 258, 0)

-- Only an unassigned field or string can short-circuit the failing VERIFY.
#guard (spend [0, 0xd0, 0x4f, 0x52, 0x20] 1).map State.dispatched == some 0
#guard (spend [0, 0xd0, 0x3f, 0x52, 0x20] 1).map State.dispatched == some 0
#guard (spend [0, 0xd0, 0x40, 0x52, 0x20]).isNone
#guard (spend [0, 0xd0, 0x38, 0x52, 0x20]).isNone
#guard (spend [0, 0x20, 0xff, 0xfd, 16, 0]).map State.dispatched == some 0
#guard (spend [0, 0xd0, 0x46]).isNone
#guard (spend [0, 0xd0, 0x46, 0x11]).isNone
#guard (spend [0, 0x5f, 0x80] 1).isNone
#guard (spend [0, 0x5f, 0xc0]).isNone

-- Dead arms still need complete frames, even when a selector looks like SUCCESS.
#guard (spend [0, 0x53, 0x11, 0, 2, 0xcf, 0]).isNone
#guard (spend [0, 0x53, 0x11, 0, 5, 0xbf, 0x32, 0, 0, 0]).isNone
#guard (spend [0, 0x53, 0x11, 0, 5, 0x10, 0, 3, 0, 0xf0]).isNone
#guard (spend [0, 0x53, 0x11, 0, 5, 0x10, 0, 2, 0, 0xf0]).map State.dispatched == some 1
#guard (spend [0, 0x53, 0x11, 0, 3, 0x60, 0x81, 0xf0]).map State.dispatched == some 1

-- Reserved selector counts and nonminimal state encodings fail preflight.
#guard (spend [0, 0x10, 0, 0xc8, 0xf0]).isNone
#guard (spend [0, 0x10, 0, 7, 0, 0, 0xf0]).isNone
#guard (spend [0, 0x10, 31, 1, 0xa0, 0xf0]).isNone
#guard (spend [0, 0x10, 1, 1, 0x20, 0xf0]).isNone
#guard (spend [0, 0xb0, 0x31]).map State.dispatched == some 0

-- Framing before JOIN and hashing raw agrees with streaming the fields separately.
private def frameSplit : Bytes :=
  [0, 0x60, 0x82, 0x20, 0x10, 0x11, 0x2f, 0, 0x12, 0, 0xc2, 0x20, 0x20,
   0x12, 15, 0xc2, 0x82, 0x10, 0xc1, 2]

#guard (spend frameSplit).map (fun s => (s.registers 0, s.registers 1, s.hashBlocks)) ==
  some (List.replicate 8 0 ++ [1] ++ List.replicate 8 0, VM.bigEndian 0x5590b4a4eb4b7a9dba75b0176d06fbda 16, 2)
#guard (spend [0, 0x60, 0x82, 0x21, 0x21]).isNone
#guard (spend [0, 0x60, 0x02, 0x21, 0x21]).map (fun s => (s.registers 0).length) == some 512

-- The first digit advances one step. The second returns its witness byte unchanged.
private def chainDigits : Bytes :=
  [0, 0x20, 2, 0, 1, 0x50, 1, 5, 0xef, 0x8f, 0x31, 1, 0, 0x61, 1, 0x81]

#guard (spend chainDigits 17 [0x42, 0x43]).map (fun s =>
    (s.remaining, s.dispatched, s.hashCalls, s.hashBlocks, s.registers 1)) ==
  some (0, 5, 1, 1, [0x87, 0x43])
#guard (spend chainDigits 16 [0x42, 0x43]).isNone
#guard (spend chainDigits 17 [0x42]).isNone
#guard (spend [0, 0x20, 1, 1, 0xe1, 0x10, 0x31, 1, 0, 0]).isNone
#guard (spend [0, 0x50, 0, 6, 0xe1, 0x10, 0x31, 1, 0, 0]).isNone

end RegScript.Extensions
