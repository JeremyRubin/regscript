import RegScript.Sha256Frame
import RegScript.Sha256Packed
import RegScript.Model

/-! SHA-256 and SHA-1 as specified in FIPS 180-4, and RIPEMD-160.
Word arithmetic wraps modulo 2^32. All three algorithms use 64-byte blocks.
The padding and digest byte order follow each algorithm's convention. -/

namespace RegScript.Hash

private def rotL (x n : UInt32) := (x <<< n) ||| (x >>> (32 - n))
private def rotR (x n : UInt32) := (x >>> n) ||| (x <<< (32 - n))
private def choose (b c d : UInt32) := (b &&& c) ^^^ ((~~~b) &&& d)
private def majority (b c d : UInt32) := (b &&& c) ^^^ (b &&& d) ^^^ (c &&& d)

private def serialize (little : Bool) (n width : Nat) : Bytes :=
  let bytes := (List.range width).map (fun i => UInt8.ofNat (n >>> (8 * i)))
  if little then bytes else bytes.reverse

private def padded (little : Bool) (input : Bytes) : Array UInt8 :=
  let zeros := (119 - input.length % 64) % 64
  (input ++ [0x80] ++ List.replicate zeros 0 ++ serialize little (8 * input.length) 8).toArray

private def paddedArray (little : Bool) (input : Bytes) : Array UInt8 :=
  let bytes := input.toArray
  let zeros := (119 - bytes.size % 64) % 64
  let bitLength := serialize little (8 * bytes.size) 8
  (bytes.push 0x80 ++ Array.replicate zeros 0).appendList bitLength

@[csimp] private theorem padded_eq_paddedArray : padded = paddedArray := by
  funext little input
  apply Array.toList_inj.mp
  simp [padded, paddedArray, Array.appendList, List.append_assoc]

private def words (little : Bool) (bytes : Array UInt8) (offset : Nat) : Array UInt32 :=
  (List.range 16).toArray.map fun i => Id.run do
    let mut value : UInt32 := 0
    for j in [0:4] do
      let shift := if little then 8 * j else 8 * (3 - j)
      value := value ||| (bytes[offset + 4 * i + j]!.toUInt32 <<< UInt32.ofNat shift)
    return value

private def readWord (little : Bool) (bytes : Array UInt8) (pos : Nat) : UInt32 :=
  let a := bytes[pos]!.toUInt32
  let b := bytes[pos + 1]!.toUInt32
  let c := bytes[pos + 2]!.toUInt32
  let d := bytes[pos + 3]!.toUInt32
  if little then a ||| (b <<< 8) ||| (c <<< 16) ||| (d <<< 24)
  else (a <<< 24) ||| (b <<< 16) ||| (c <<< 8) ||| d

private def readWords (little : Bool) (bytes : Array UInt8) (offset : Nat) : Array UInt32 :=
  (List.range 16).toArray.map fun i => readWord little bytes (offset + 4 * i)

@[csimp] private theorem words_eq_readWords : words = readWords := by
  funext little bytes offset
  unfold words readWords
  congr 1
  funext i
  cases little <;> simp [readWord, Std.Legacy.Range.size, List.range']

private def compressAll {State : Type} (little : Bool) (input : Bytes)
    (initial : State) (compress : State → Vector UInt32 16 → State) : State := Id.run do
  let bytes := padded little input
  let mut state := initial
  for i in [0:bytes.size / 64] do
    state := compress state ⟨words little bytes (64 * i), by simp [words]⟩
  return state

private structure Five where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32

private def initialFive : Five := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

private def outputFive (little : Bool) (s : Five) : Bytes :=
  [s.a,s.b,s.c,s.d,s.e].flatMap (fun v => serialize little v.toNat 4)

structure RoundWords where
  add : UInt32 → UInt32 → UInt32
  xor : UInt32 → UInt32 → UInt32
  choose : UInt32 → UInt32 → UInt32 → UInt32
  majority : UInt32 → UInt32 → UInt32 → UInt32

@[macro_inline] def nativeWords : RoundWords := ⟨(· + ·), (· ^^^ ·), choose, majority⟩

private def sha1Block (ops : RoundWords) (state : Five) (block : Array UInt32) : Five := Id.run do
  let mut w := block
  let mut s := state
  for i in [0:80] do
    if 16 ≤ i then
      w := w.push (rotL (ops.xor (ops.xor w[i-3]! w[i-8]!) (ops.xor w[i-14]! w[i-16]!)) 1)
    let (f,k) := if i < 20 then (ops.choose s.b s.c s.d, 0x5a827999)
      else if i < 40 then (ops.xor (ops.xor s.b s.c) s.d, 0x6ed9eba1)
      else if i < 60 then (ops.majority s.b s.c s.d, 0x8f1bbcdc)
      else (ops.xor (ops.xor s.b s.c) s.d, 0xca62c1d6)
    s := ⟨ops.add (ops.add (ops.add (ops.add (rotL s.a 5) f) s.e) k) w[i]!, s.a, rotL s.b 30, s.c, s.d⟩
  return ⟨ops.add state.a s.a, ops.add state.b s.b, ops.add state.c s.c, ops.add state.d s.d, ops.add state.e s.e⟩

def sha1With (ops : RoundWords) (input : Bytes) : Bytes :=
  outputFive false (compressAll false input initialFive (fun s w => sha1Block ops s w.toArray))

def sha1 := sha1With nativeWords

@[macro_inline] def blockWords (ops : RoundWords) : Sha256Core.Ops UInt32 :=
  ⟨id, ops.add, ops.xor, ops.choose, ops.majority, rotR, (· >>> ·)⟩

@[macro_inline] def sha256WithBlock
    (compress : Sha256Core.State UInt32 → Vector UInt32 16 → Sha256Core.State UInt32)
    (input : Bytes) : Bytes :=
  let initial := ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
    0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩
  let s := compressAll false input initial compress
  [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].flatMap (fun v => serialize false v.toNat 4)

private def compressWords (ops : RoundWords) :=
  Sha256Core.block (blockWords ops)

@[inline] private def compressPacked (ops : RoundWords) :=
  Sha256Core.wordBlock (blockWords ops)

@[csimp] private theorem compressWords_packed : compressWords = compressPacked := by
  funext ops s w
  exact (Sha256Core.wordBlock_eq _ _ _).symm

@[macro_inline] def sha256With (ops : RoundWords) : Bytes → Bytes :=
  sha256WithBlock (fun s w => compressWords ops s w.toArray)

/-- The canonical driver agrees with the padded block stream used to
compile arbitrary fixed-length messages into Boolean circuits. -/
theorem sha256WithBlock_as_plan
    (compress : Sha256Core.State UInt32 → Vector UInt32 16 → Sha256Core.State UInt32)
    (input : Bytes) :
    sha256WithBlock compress input =
      Sha256Frame.digestBytes (Sha256Frame.process id Sha256Frame.bigWord compress Sha256Frame.initial input) := by
  have load (bytes : Array UInt8) (b : Nat) :
      (⟨words false bytes (64*b), by simp [words]⟩ : Vector UInt32 16) =
        Sha256Frame.blockWords 0 Sha256Frame.bigWord bytes b := by
    apply Vector.ext
    intro j hj
    simp only [Vector.getElem_mk, words_eq_readWords, readWords, Array.getElem_map, List.getElem_toArray,
      List.getElem_range, readWord, Bool.false_eq_true, if_false, Sha256Frame.blockWords,
      Vector.getElem_ofFn, Sha256Frame.bigWord, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    rfl
  have pad : padded false input = (input ++ (Sha256Frame.suffix input.length).map id).toArray := by
    simp [padded, Sha256Frame.suffix, serialize, List.append_assoc]
  unfold sha256WithBlock compressAll Sha256Frame.process
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_one_sub_one, Nat.div_one, List.forIn_pure_yield_eq_foldl,
    ← List.range_eq_range', load, pad]
  rfl

def sha256 := sha256With nativeWords

private def ml : Array Nat := #[
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]

private def mr : Array Nat := #[
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]

private def rl : Array UInt32 := #[
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]

private def rr : Array UInt32 := #[
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

private def kl : Array UInt32 := #[
  0x0, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e]

private def kr : Array UInt32 := #[
  0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0x0]

def ripemdF (r : Nat) (b c d : UInt32) : UInt32 :=
  match r with
  | 0 => b ^^^ c ^^^ d
  | 1 => (b &&& c) ||| ((~~~b) &&& d)
  | 2 => (b ||| (~~~c)) ^^^ d
  | 3 => (b &&& d) ||| (c &&& (~~~d))
  | _ => b ^^^ (c ||| (~~~d))

private def ripemdRound (ops : RoundWords) (f : Nat → UInt32 → UInt32 → UInt32 → UInt32)
    (r : Nat) (word constant rotation : UInt32) (s : Five) : Five :=
  let next := ops.add (rotL (ops.add (ops.add (ops.add s.a (f r s.b s.c s.d)) word) constant) rotation) s.e
  ⟨s.e, next, s.b, rotL s.c 10, s.d⟩

private def ripemdBlock (ops : RoundWords) (f : Nat → UInt32 → UInt32 → UInt32 → UInt32)
    (s : Five) (w : Array UInt32) : Five := Id.run do
  let mut l := s
  let mut r := s
  for i in [0:80] do
    let round := i / 16
    l := ripemdRound ops f round w[ml[i]!]! kl[round]! rl[i]! l
    r := ripemdRound ops f (4-round) w[mr[i]!]! kr[round]! rr[i]! r
  return ⟨ops.add (ops.add s.b l.c) r.d,ops.add (ops.add s.c l.d) r.e,ops.add (ops.add s.d l.e) r.a,ops.add (ops.add s.e l.a) r.b,ops.add (ops.add s.a l.b) r.c⟩

def ripemd160With (ops : RoundWords) (f : Nat → UInt32 → UInt32 → UInt32 → UInt32)
    (input : Bytes) : Bytes :=
  outputFive true (compressAll true input initialFive (fun s w => ripemdBlock ops f s w.toArray))

def ripemd160 := ripemd160With nativeWords ripemdF

@[simp] theorem sha256_length (bs : Bytes) : (sha256 bs).length = 32 := by
  simp [sha256, sha256With, sha256WithBlock, List.flatMap_cons, serialize]

@[simp] theorem sha1_length (bs : Bytes) : (sha1 bs).length = 20 := by
  simp [sha1, sha1With, outputFive, List.flatMap_cons, serialize]

@[simp] theorem ripemd160_length (bs : Bytes) : (ripemd160 bs).length = 20 := by
  simp [ripemd160, ripemd160With, outputFive, List.flatMap_cons, serialize]

-- Published two-block padding vector, also shared by SHA-1 and RIPEMD-160.
private def testMessage : Bytes :=
  "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.data.toList

#guard sha256 testMessage == [
  0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
  0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
  0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
  0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1]

#guard sha1 testMessage == [
  0x84, 0x98, 0x3e, 0x44, 0x1c, 0x3b, 0xd2, 0x6e,
  0xba, 0xae, 0x4a, 0xa1, 0xf9, 0x51, 0x29, 0xe5,
  0xe5, 0x46, 0x70, 0xf1]

#guard ripemd160 testMessage == [
  0x12, 0xa0, 0x53, 0x38, 0x4a, 0x9c, 0x0c, 0x88,
  0xe4, 0x05, 0xa0, 0x6c, 0x27, 0xdc, 0xf4, 0x9a,
  0xda, 0x62, 0xeb, 0x2b]

end RegScript.Hash
