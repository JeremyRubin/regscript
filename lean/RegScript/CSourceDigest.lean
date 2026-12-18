import RegScript.HashPricing
import RegScript.HashPrograms
import RegScript.CSourceCharge
import RegScript.Common

namespace RegScript.CSource.Digest
open VM

inductive Algorithm where | sha256 | ripemd160 | sha1
  deriving DecidableEq, Repr

def Algorithm.width : Algorithm → Nat
  | .sha256 => 32
  | .ripemd160 | .sha1 => 20

def Algorithm.run (ctx : Context) : Algorithm → Bytes → Bytes
  | .sha256 => ctx.sha256
  | .ripemd160 => ctx.ripemd160
  | .sha1 => ctx.sha1

open RestrictedC.Verifier (Expr Stmt)

/-- The pointer tested on the left of && is the one invoked on the right.
Check the projection through the machine on both sides. -/
private def field (name : String) : Expr → Bool
  | .convert .unqual _ (.arrow f _ (.load (.arrow "v" _ (.load (.param "m" _))))) => f == name
  | _ => false

private def guardedCall : Stmt → Bool
  | .block [.ret (.convert .truth "_Bool" (.op "&&" "int" test
       (.convert .integral "int" (.call "_Bool" fn
         [user, .load (.param "algorithm" "RsHash"), .load (.param "parts" "const RsSpan *"),
          .load (.param "count" "size_t"), .load (.param "out" "uint8_t *")]))))] =>
    field "digest" test && field "digest" fn && field "user" user
  | _ => false

private theorem callback_shape :
    guardedCall RestrictedC.Verifier.Hash.digest.body = true := rfl

abbrev Output (alg : Algorithm) := {bs : Bytes // bs.length = alg.width}
abbrev Provider := (alg : Algorithm) → List Bytes → Option (Output alg)

/-- The embedding installs a callback that either fills its entire fixed
size C output or declines. Input spans retain their order. -/
def invoke (provider : Option Provider) (alg : Algorithm) (parts : List Bytes) : Option (Output alg) := do
  guard (guardedCall RestrictedC.Verifier.Hash.digest.body && provider.isSome)
  let run ← provider
  run alg parts

def canonical (ctx : Context) : Provider := fun alg parts =>
  let bs := alg.run ctx parts.flatten
  if h : bs.length = alg.width then some ⟨bs, h⟩ else none

def call (ctx : Context) (alg : Algorithm) (parts : List Bytes) : Option Bytes :=
  (invoke (some (canonical ctx)) alg parts).map Subtype.val

theorem call_eq (ctx : Context) (alg : Algorithm) (parts : List Bytes) :
    call ctx alg parts = (do
      let bs := alg.run ctx parts.flatten
      guard (bs.length = alg.width)
      return bs) := by
  by_cases h : (alg.run ctx parts.flatten).length = alg.width <;>
    simp [call, invoke, canonical, callback_shape, guard, h, failure, Alternative.failure]

def blocks (abi : Charge.SizeABI) (n : Nat) :=
  RestrictedC.Pricing.padding.run (Charge.spanUnits abi) n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem blocks_eq (abi : Charge.SizeABI) (n : Nat) (len : n ≤ 1024) :
    blocks abi n = (n + 72) / 64 := by
  have table : ∀ i : Fin 1025, blocks .word32 i.val = (i.val + 72)/64 ∧
      blocks .word64 i.val = (i.val + 72)/64 := by decide +kernel
  have both := table ⟨n, by omega⟩
  cases abi with | word32 => exact both.1 | word64 => exact both.2

end RegScript.CSource.Digest
