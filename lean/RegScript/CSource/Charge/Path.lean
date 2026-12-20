import RegScript.CSource.Charge.Receipt
import RegScript.CSource.Hash.Parser
import RegScript.CSource.Dispatch.Switch

namespace RegScript.CSource.PathPrice
open RestrictedC.Verifier Clang
open RestrictedC.Pricing (Op)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem program : Clang.read Hash.importedPath = Dispatch.lookup "path" :=
  Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 7) (by decide))

def read (p : Program) := HashPath.decode (p.tree false)

theorem imported : (Clang.read Hash.importedPath).bind read = some HashPath.rules := by
  cases ok : Clang.read Hash.importedPath with
  | none => rw [program] at ok; contradiction
  | some p =>
    rw [Option.bind_some,read,← Clang.sound ok]
    exact (Option.some_get HashPath.decoded).symm

def code : HashPath.Rules := ((Dispatch.lookup "path").bind read).get (by
  rw [← program,imported]; rfl)

theorem code_eq : code = HashPath.rules := by
  unfold code
  simp only [← program,imported,Option.get_some]

/-- The sibling read multiplies in unsigned int before conversion
to size_t. The product fits even at the maximum depth and node size. -/
def siblingBytes (depth size : Nat) := Op.mul.word 32 depth size

theorem siblingBytes_eq (mode packed : UInt8) :
    siblingBytes (HashPath.depth mode) (HashPath.nodeBytes packed) =
      HashPath.depth mode * HashPath.nodeBytes packed := by
  have depth : HashPath.depth mode ≤ 127 := by rw [HashPath.depth_eq]; omega
  have size : HashPath.nodeBytes packed ≤ 32 := by rw [HashPath.size_eq]; omega
  have limit := Nat.mul_le_mul depth size
  exact (Op.mul.exact (by decide : 32 ≤ 32) (x := HashPath.depth mode) (y := HashPath.nodeBytes packed)
    (by omega) (by omega) (by unfold Op.safe; omega)).1

/-- Each factor is multiplied at 32 bits. Both additions are in
size_t. The length guard follows the two pricing calls. -/
def preimage (pre width size : Nat) :=
  let (w,n) := code.input.factors
  Op.add.word 64 (Op.add.word 64 pre (Op.mul.word 32 w width)) (Op.mul.word 32 n size)

private theorem double (v : Nat) (small : v ≤ 32) : Op.mul.word 32 2 v = 2 * v :=
  (Op.mul.exact (by decide : 32 ≤ 32) (x := 2) (y := v) (by decide) (by omega)
    (by unfold Op.safe; omega)).1

private theorem add (x y : Nat) (bound : x+y < 2^31) : Op.add.word 64 x y = x+y :=
  (Op.add.exact (by decide : 32 ≤ 64) (x := x) (y := y) (by omega) (by omega) bound).1

theorem preimage_eq (pre : Nat) (packed : UInt8) (room : pre ≤ 520) :
    preimage pre (HashPath.width packed) (HashPath.nodeBytes packed) =
      HashPath.parentBytes pre (HashPath.width packed) (HashPath.nodeBytes packed) := by
  have width := (HashPath.width_bounds packed).2.1
  have size : HashPath.nodeBytes packed ≤ 32 := by rw [HashPath.size_eq]; omega
  simp only [preimage,code_eq,HashPath.inputs,HashPath.parent_eq,
    double _ (by omega : HashPath.width packed ≤ 32),double _ size]
  rw [add pre _ (by omega),add _ _ (by omega)]

structure Meter where
  bytes : Nat
  blocks : Nat
  work : Nat

def meter (pre width size depth leaf : Nat) : Meter :=
  let n := preimage pre width size
  let blocks := Price.logical .word64 n size depth leaf
  let work := Price.path .word64 n depth leaf
  ⟨n,blocks.toUInt32.toNat,work⟩

/-- No premise mentions the later preimage test. The operand bound
suffices for both charges and the uint32_t receipt conversion. -/
theorem meter_eq (pre : Nat) (packed mode : UInt8) (room : pre ≤ 520) :
    let w := HashPath.width packed
    let n := HashPath.nodeBytes packed
    let d := HashPath.depth mode
    let f := HashPath.hasLeaf mode
    let parent := HashPath.parentBytes pre w n
    meter pre w n d f =
      ⟨parent,Price.logical .word64 parent n d f,Price.path .word64 parent d f⟩ := by
  have fit := (Price.before_guard .word64 pre packed mode (by omega)).2.2.1
  simp only [meter,preimage_eq _ _ room,UInt32.toNat_ofNat_of_lt' fit]

end RegScript.CSource.PathPrice
