import RegScript.CSource.Hash.ChainLoop
import RegScript.ReleaseHashRounds

namespace RegScript.CSource.ChainCall
open RestrictedC.Verifier Clang HashChain VM

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem program : Clang.read Hash.importedChain = Dispatch.lookup "chain" :=
  Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 6) (by decide))

def read (p : Program) := HashChain.decode (p.tree false)

theorem imported : (Clang.read Hash.importedChain).bind read = some HashChain.rules := by
  cases ok : Clang.read Hash.importedChain with
  | none => rw [program] at ok; contradiction
  | some p =>
    rw [Option.bind_some,read,← Clang.sound ok]
    exact (Option.some_get HashChain.decoded).symm

def code : ChainSpec := ((Dispatch.lookup "chain").bind read).get (by
  rw [← program,imported]; rfl)

theorem code_eq : code = HashChain.rules := by
  unfold code
  simp only [← program,imported,Option.get_some]

private def value (first : Nat) (stop : UInt8) (width : Nat) : ChainSpec.Word → UInt32
  | .start => first.toUInt32
  | .stop => stop.toUInt32
  | .width => width.toUInt32

def rounds (first : Nat) (stop : UInt8) (width : Nat) : Nat :=
  let load := value first stop width
  (load code.subtract.1 - load code.subtract.2).toNat

/-- Admission compares the full integer with the byte endpoint before
the cast to unsigned. Thus neither narrowing nor subtraction wraps. -/
theorem rounds_eq (first : Nat) (stop : UInt8) (width : Nat) (ok : first ≤ stop.toNat) :
    rounds first stop width = stop.toNat - first := by
  have narrowed : first.toUInt32.toNat = first :=
    UInt32.toNat_ofNat_of_lt' (by change first < 2^32; have := stop.toNat_lt; omega)
  have le : first.toUInt32 ≤ stop.toUInt32 := by
    rwa [UInt32.le_iff_toNat_le, narrowed, UInt8.toNat_toUInt32]
  rw [rounds,code_eq,HashChain.layout]
  exact (UInt32.toNat_sub_of_le _ _ le).trans (by rw [narrowed,UInt8.toNat_toUInt32])

abbrev Provider := List Bytes → Bytes → UInt32 → UInt32 → UInt32 → Option Bytes

/-- A callback borrows the prefix and state. Its result denotes the
written span on success and failure aborts the call. Require the VM
contract only on arguments the declared handler can pass. -/
def Agrees (ctx : Context) : Option Provider → Prop
  | none => True
  | some f => ∀ (parts : List Bytes) (state : Bytes) (first stop width : UInt32),
    parts.length ≤ 62 → parts.flatten.length + width.toNat + state.length ≤ 1024 →
    1 ≤ state.length → state.length ≤ 32 → 1 ≤ width.toNat → width.toNat ≤ 8 →
    first.toNat < stop.toNat → stop.toNat ≤ 255 →
    f parts state first stop width = chainRounds ctx parts.flatten width.toNat state.length
      first.toNat (stop.toNat-first.toNat) state

def invoke (ctx : Context) (callback : Option Provider) (parts : List Bytes) (state : Bytes)
    (first : Nat) (stop : UInt8) (width : Nat) : Option Bytes :=
  let load := value first stop width
  match callback with
  | some f =>
    let (x,y,z) := code.accelerated
    f parts state (load x) (load y) (load z)
  | none =>
    let (x,y,z) := code.portable
    PortableChain.execute ctx parts (load z).toNat (load x).toNat (load y).toNat state

/-- The presence of the callback selects it even if it returns false. -/
theorem installed (ctx : Context) (f : Provider) (parts : List Bytes) (state : Bytes)
    (first : Nat) (stop : UInt8) (width : Nat) :
    invoke ctx (some f) parts state first stop width =
      f parts state first.toUInt32 stop.toUInt32 width.toUInt32 := by
  rw [invoke,code_eq,HashChain.layout]
  rfl

theorem invoke_eq (ctx : Context) (callback : Option Provider) (agrees : Agrees ctx callback)
    (parts : List Bytes) (state : Bytes) (first : Nat) (stop : UInt8) (width : Nat)
    (room : parts.length ≤ 62) (capacity : parts.flatten.length + width + state.length ≤ 1024)
    (one : 1 ≤ state.length) (size : state.length ≤ 32) (lo : 1 ≤ width) (hi : width ≤ 8)
    (positive : first < stop.toNat) :
    invoke ctx callback parts state first stop width =
      ReleaseHashRounds.chain true ctx parts width state.length first stop.toNat state := by
  have limit : stop.toNat ≤ 255 := Nat.le_of_lt_succ stop.toNat_lt
  have index : first.toUInt32.toNat = first :=
    UInt32.toNat_ofNat_of_lt' (by change first < 2^32; omega)
  have counter : width.toUInt32.toNat = width :=
    UInt32.toNat_ofNat_of_lt' (by change width < 2^32; omega)
  simp only [ReleaseHashRounds.chain,guard,lo,hi,Nat.le_of_lt positive,limit,and_self,↓reduceIte,pure_bind]
  cases callback with
  | none =>
    rw [invoke,code_eq,HashChain.layout]
    simp only [value,index,counter,UInt8.toNat_toUInt32]
    exact PortableChain.execute_eq _ _ _ _ _ _ room lo hi size positive limit
  | some f =>
    rw [installed,HashExec.rounds_eq _ _ _ _ _ _ _ lo hi (by omega)]
    have answer := agrees parts state first.toUInt32 stop.toUInt32 width.toUInt32 room
    simp only [index,counter,UInt8.toNat_toUInt32] at answer
    exact answer capacity one size lo hi positive limit

end RegScript.CSource.ChainCall
