import RegScript.CSourceCompute
import RegScript.CSource.Dispatch.Switch
import RegScript.CSource.Hash.Parser
import RegScript.Verifier.Source.Hash
import RegScript.CSourceCharge
import RegScript.Common

namespace RegScript.CSource.Digest
open VM
open RestrictedC.Verifier Clang

abbrev Output := {bs : Bytes // bs.length = 32}
abbrev Provider := List Bytes → Option Output

private def verifier : Expr → Bool
  | .load (.arrow "v" "const RsVerifier *" (.load (.param "m" "Machine *"))) => true
  | _ => false

private def callback : Expr → Bool
  | .convert .unqual "_Bool (*)(void *, const RsSpan *, size_t, uint8_t *)"
      (.arrow "digest" "_Bool (*const)(void *, const RsSpan *, size_t, uint8_t *)" base) =>
    verifier base
  | _ => false

private def applyCallback (f : Provider) (parts : List Bytes) :
    Expr → Option (Option Output)
  | .convert .integral "int" (.call "_Bool" fn
      [.convert .unqual "void *" (.arrow "user" "void *const" base),
       .load (.param "parts" "const RsSpan *"),
       .load (.param "count" "size_t"),.load (.param "out" "uint8_t *")]) => do
    guard (callback fn && verifier base)
    return f parts
  | _ => none

/-- A null pointer returns false without evaluating the call. The host
closure captures its user pointer and fills the whole fixed-width span
on success. A stuck evaluation has no outer result. -/
def run (provider : Option Provider) (parts : List Bytes) (p : Program) :
    Option (Option Output) := do
  let [⟨"m","Machine *",none,none,false⟩,
       ⟨"parts","const RsSpan *",none,none,false⟩,⟨"count","size_t",none,none,false⟩,
       ⟨"out","uint8_t *",none,none,false⟩] := p.params | none
  let .block [.ret (.convert .truth "_Bool" (.op "&&" "int" test call))] := p.body | none
  guard (callback test)
  let some f := provider | return none
  applyCallback f parts call

theorem program : Clang.read Hash.importedDigest = Dispatch.lookup "digest" :=
  Release.hash_read _ (List.getElem_mem (l := Release.hash) (n := 1) (by decide))

theorem digest (provider : Option Provider) (parts : List Bytes) :
    (Clang.read Hash.importedDigest).bind (run provider parts) =
      some (provider.bind fun f => f parts) := by
  rw [program]
  cases provider <;> rfl

def invoke (provider : Option Provider) (parts : List Bytes) : Option Output :=
  ((Dispatch.lookup "digest").bind (run provider parts)).join

theorem invoke_eq (provider : Option Provider) (parts : List Bytes) :
    invoke provider parts = (provider.bind fun f => f parts) := by
  rw [invoke,← program,digest]
  rfl

def canonical (ctx : Context) : Provider := fun parts =>
  let bs := ctx.sha256 parts.flatten
  if h : bs.length = 32 then some ⟨bs, h⟩ else none

def call (ctx : Context) (parts : List Bytes) : Option Bytes :=
  (invoke (some (canonical ctx)) parts).map Subtype.val

theorem call_eq (ctx : Context) (parts : List Bytes) :
    call ctx parts = (do
      let bs := ctx.sha256 parts.flatten
      guard (bs.length = 32)
      return bs) := by
  rw [call,invoke_eq]
  by_cases h : (ctx.sha256 parts.flatten).length = 32 <;>
    simp [canonical, guard, h, failure, Alternative.failure]

def blocks (abi : Charge.SizeABI) (n : Nat) :=
  Compute.code.blocks.run ⟨Charge.spanUnits abi,id⟩ (Compute.arguments Compute.code.blocks.args [n])

theorem blocks_eq (abi : Charge.SizeABI) (n : Nat) (len : n ≤ 1024) :
    blocks abi n = (n + 72) / 64 := by
  rw [blocks,Compute.padding_eq,Charge.spanUnits_exact _ _ _ (by decide) (by omega),
    Charge.size_code,RestrictedC.units_eval]
  omega

end RegScript.CSource.Digest
