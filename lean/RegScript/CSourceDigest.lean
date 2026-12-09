import RegScript.CSourceFrontend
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

private def lines (checked : Bool) := [
  "static _Bool digest(Machine *m, RsHash algorithm, const RsSpan *parts, size_t count, uint8_t *out) {",
  "    return " ++ (if checked then "m->v->digest && " else "") ++
    "m->v->digest(m->v->user, algorithm, parts, count, out);", "}"]

private def helper : {b : Bool // cHandlerLines! "hash.c" "digest" = lines b} := ⟨true, by decide +kernel⟩

abbrev Output (alg : Algorithm) := {bs : Bytes // bs.length = alg.width}
abbrev Provider := (alg : Algorithm) → List Bytes → Option (Output alg)

/-- The embedding installs a callback that either fills its entire fixed
size C output or declines. Input spans retain their order. -/
def invoke (provider : Option Provider) (alg : Algorithm) (parts : List Bytes) : Option (Output alg) := do
  if helper.val then guard provider.isSome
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
    simp [call, invoke, canonical, helper, guard, h, failure, Alternative.failure]

private def blockLines (padding width : Nat) := [
  "static size_t blocks(size_t len) {", s!"    return units(len + {padding}, {width});", "}"]

private def blockParams : {p : Nat × Nat // cHandlerLines! "hash.c" "blocks" = blockLines p.1 p.2} :=
  ⟨(9, 64), by decide +kernel⟩

def blocks (abi : Charge.SizeABI) (n : Nat) :=
  Charge.spanUnits abi (n + blockParams.val.1) blockParams.val.2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem blocks_eq (abi : Charge.SizeABI) (n : Nat) (len : n ≤ 1024) :
    blocks abi n = (n + 72) / 64 := by
  have table : ∀ i : Fin 1025, blocks .word32 i.val = (i.val + 72)/64 ∧
      blocks .word64 i.val = (i.val + 72)/64 := by decide +kernel
  have both := table ⟨n, by omega⟩
  cases abi with | word32 => exact both.1 | word64 => exact both.2

end RegScript.CSource.Digest
