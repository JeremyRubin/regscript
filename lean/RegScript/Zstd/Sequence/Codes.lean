/-! Predefined sequence codes in symbol order, independent of the C
generator. A count of -1 reserves a single low-probability state. -/
namespace RegScript.Zstd.Wire

open List (replicate range')

def llDefault : List Int :=
  [4, 3] ++ replicate 11 2 ++ replicate 3 1 ++ replicate 9 2 ++
  [3, 2] ++ replicate 5 1 ++ replicate 4 (-1)

def ofDefault : List Int :=
  replicate 6 1 ++ replicate 3 2 ++ replicate 15 1 ++ replicate 5 (-1)

def mlDefault : List Int :=
  [1, 4, 3] ++ replicate 6 2 ++ replicate 37 1 ++ replicate 7 (-1)

private def shortLengths (direct : Nat) :=
  replicate direct 0 ++ replicate 4 1 ++ [2, 2, 3, 3]

def llBits := shortLengths 16 ++ [4] ++ range' 6 11
def mlBits := shortLengths 32 ++ [4, 4, 5] ++ range' 7 10

/-- Each length code follows the preceding code's entire range. -/
private def bases (start : Nat) : List Nat → List Nat
  | [] => []
  | width :: rest => start :: bases (start + 2 ^ width) rest

def llBase := bases 0 llBits
def mlBase := bases 3 mlBits

end RegScript.Zstd.Wire
