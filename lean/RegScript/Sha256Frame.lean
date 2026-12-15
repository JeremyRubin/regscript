import RegScript.Sha256Core

namespace RegScript.Sha256Frame

/-- The final eight bytes are the low 64 bits of the bit length, MSB
first. Padding and block indices depend only on the public input extent. -/
def suffix (length : Nat) : List UInt8 :=
  (0x80 : UInt8) :: (List.replicate ((119 - length % 64) % 64) (0 : UInt8) ++
    ((List.range 8).map fun i => UInt8.ofNat ((8*length) >>> (8*i))).reverse)

def blockWords (zero : a) (join : a → a → a → a → b) (bytes : Array a) (block : Nat) :
    Vector b 16 := Vector.ofFn fun i =>
  let p := 64*block + 4*i.val
  join (bytes[p]?.getD zero) (bytes[p+1]?.getD zero)
    (bytes[p+2]?.getD zero) (bytes[p+3]?.getD zero)

def process (literal : UInt8 → a) (join : a → a → a → a → b)
    (step : s → Vector b 16 → s) (initial : s) (input : List a) : s :=
  let bytes := (input ++ (suffix input.length).map literal).toArray
  (List.range (bytes.size/64)).foldl (fun st i => step st (blockWords (literal 0) join bytes i)) initial

private theorem map_get (f : a → b) (xs : Array a) (i : Nat) (fill : a) :
    f (xs[i]?.getD fill) = ((xs.map f)[i]?).getD (f fill) := by
  rw [Array.getElem?_map]
  cases xs[i]? <;> rfl

/-- Changing word and byte interpretations commutes with padding,
message loads and chaining. No assumption about the message length
or block contents appears in this theorem. -/
theorem process_map (byte : a → a') (word : b → b') (state : s → s')
    (literal : UInt8 → a) (literal' : UInt8 → a') (join : a → a → a → a → b)
    (join' : a' → a' → a' → a' → b') (step : s → Vector b 16 → s)
    (step' : s' → Vector b' 16 → s') (initial : s) (input : List a)
    (hc : ∀ c, byte (literal c) = literal' c)
    (hw : ∀ p q r t, word (join p q r t) = join' (byte p) (byte q) (byte r) (byte t))
    (hs : ∀ st ws, state (step st ws) = step' (state st) (ws.map word)) :
    state (process literal join step initial input) =
      process literal' join' step' (state initial) (input.map byte) := by
  let bytes := (input ++ (suffix input.length).map literal).toArray
  have fields (i : Nat) : (blockWords (literal 0) join bytes i).map word =
      blockWords (literal' 0) join' (bytes.map byte) i := by
    apply Vector.ext
    intro j hj
    simp only [blockWords, Vector.getElem_map, Vector.getElem_ofFn, hw]
    simp only [map_get byte bytes, hc]
  have pad : ((input.map byte) ++ (suffix (input.map byte).length).map literal').toArray = bytes.map byte := by
    simp [bytes, List.map_append, List.map_map, Function.comp_def, hc]
  unfold process
  rw [pad]
  dsimp only
  rw [Array.size_map]
  change state ((List.range (bytes.size / 64)).foldl _ initial) = _
  generalize List.range (bytes.size/64) = blocks
  induction blocks generalizing initial with
  | nil => rfl
  | cons i tail ih => rw [List.foldl_cons, List.foldl_cons, ih, hs, fields]

def bigWord (a b c d : UInt8) : UInt32 :=
  (a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32

def initial : Sha256Core.State UInt32 :=
  ⟨0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
   0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19⟩

def digestBytes (s : Sha256Core.State UInt32) : List UInt8 :=
  [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].flatMap fun w =>
    ((List.range 4).map fun i => UInt8.ofNat (w.toNat >>> (8*i))).reverse

end RegScript.Sha256Frame
