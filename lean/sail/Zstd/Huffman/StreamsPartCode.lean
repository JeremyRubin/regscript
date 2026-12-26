import Zstd.Huffman.StreamsMarkerCode

/-! Four unrolled calls to start_bits. Each call reads the last
    byte before recording the cursor. The last stream gets all
    remaining bytes in place of an explicit length. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block.Streams

noncomputable section

inductive Part | first | second | third | last

namespace Part

def pc : Part → Nat | first => 230 | second => 458 | third => 784 | last => 889
def mark : Part → Nat | first => 235 | second => 463 | third => 789 | last => 895
def test : Part → Nat | first => 239 | second => 467 | third => 792 | last => 898
def pop : Part → Nat | first => 422 | second => 748 | third => 858 | last => 1444
def slot : Part → Nat | first => 112 | second => 128 | third => 144 | last => 160
def src : Part → Nat | first | second => 6 | third => 5 | last => 15
def cmp : Part → Nat | first => 7 | second => 28 | third => 6 | last => 16
def mask : Part → Nat | first | second => 7 | third => 6 | last => 16
def tmp : Part → Nat | first | second => 28 | third => 7 | last => 17
def scaled : Part → Nat | first => 16 | second => 5 | third => 17 | last => 12
def base : Part → Nat | first | second => 17 | third | last => 16
def index : Part → Nat | first => 16 | second => 7 | third => 17 | last => 12

def ptr (p : Part) (op : Alu) (v : Registers) :=
  match p with
  | first => op.plus (v 12) 6
  | second => op.plus (v 17) (v 15)
  | third => op.plus (v 17) (v 16)
  | last => op.plus (v 16) (v 12)

def before (p : Part) (op : Alu) (v : Registers) :=
  match p with
  | first => op.plus (v 15) (2^64-1)
  | second => op.plus (v 16) (2^64-1)
  | third => op.plus (v 12) (2^64-1)
  | last => op.plus (v 15) (op.xor (v 12) (2^64-1))

def loaded (p : Part) (op : Alu) (v : Registers) (x : Nat) :=
  let start := p.ptr op v
  let n := p.before op v
  let addr := op.plus start n
  match p with
  | first => put (put (put (put v 17 start) 16 n) 5 addr) 6 x
  | second => put (put (put (put v 17 start) 7 n) 15 addr) 6 x
  | third => put (put (put (put v 16 start) 17 n) 5 addr) 5 x
  | last =>
    let r := put (put v 16 start) 12 (op.xor (v 12) (2^64-1))
    put (put (put r 12 n) 15 addr) 15 x

def marked (p : Part) (op : Alu) (v : Registers) :=
  let r := match p with
    | first => put v 5 (op.minus (v 23) (v 15))
    | second => put v 15 (op.minus (v 5) (v 16))
    | third | last => v
  put (put r p.cmp (op.plus 0 1)) p.scaled (op.left (v p.index) 3)

def readSteps : Part → Nat | last => 6 | _ => 5
def markSteps : Part → Nat | first | second => 4 | _ => 3

end Part

structure PartCode (code : List Insn) (start : Nat) (p : Part) : Prop where
  read : ∀ op t, runSegment code op p.readSteps (start+p.pc) t =
    .read 1 (op.plus (op.plus (p.ptr op t) (p.before op t)) 0) fun x =>
      let u := p.loaded op t x
      if x = 0 then .tail (address (start+502)) u else .tail (address (start+p.mark)) u
  mark : ∀ op t, runSegment code op p.markSteps (start+p.mark) t =
    .write 8 (op.plus (t 2) p.slot) (t p.base) (.tail (address (start+p.test)) (p.marked op t))
  marker : MarkerCode code (start+p.test) (start+p.pop) p.src p.cmp p.src p.mask p.tmp


end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Streams
