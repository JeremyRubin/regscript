import Zstd.Huffman.QueueCopy
import Zstd.Huffman.QueueZero

/-! The compiler emits two versions of the cursor loop. Each visit
    has its own registers, branch targets and return convention.
    Both traverse the same list of prepared streams. -/
namespace RegScript.RV64.SailProof.ZstdOp.Emit

open Zstd.LiteralSource

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {domain : Nat → Prop} {s : Cpu} {v w u : Registers} {m a : RAM}
  {ptr idx width frame work lo hi dst n base left next fuel : Nat}
  {tree : Zstd.Huffman} {ss rest : List Segment} {seg : Segment}
  {input old output : ByteArray}

structure Site where
  view : Registers → Registers
  kept : Registers → Registers → Prop
  trans : ∀ {u v w}, kept u v → kept v w → kept u w
  ready : Registers → RAM → Prop
  entry : Nat
  accept : Nat
  reject : Nat
  ok : Registers → Prop
  failed : Registers → Prop

variable {site : Site} {total available : Nat}

def Visit (site : Site) (domain : Nat → Prop) (s : Cpu) (u : Registers) (m : RAM)
    (old : ByteArray) (idx total width available left : Nat)
    (result : Option (Nat × ByteArray)) : Prop :=
  let r := site.view u
  let n := min (r 8) available
  ∃ k v a, site.kept u v ∧
    match result with
    | none => PartOutside r m a idx n ∧ site.failed v ∧
        Link.AtPC Verifier.text domain s k site.reject v a
    | some (next,out) =>
        Update r m a idx total width available left n next ∧ Appended old out a (r 10) n ∧
        if r 8 = n then site.ok v ∧ Link.AtPC Verifier.text domain s k site.accept v a
        else site.ready v a ∧ site.view v 8 = r 8-n ∧ site.view v 9 = r 9 ∧
          site.view v 10 = r 10+n ∧ site.view v 18 = r 18 ∧
          site.view v 17 = nextAvailable (total-n) width (available-n) ∧
          Link.AtPC Verifier.text domain s k site.entry v a

def Visits (site : Site) (domain : Nat → Prop) : Prop :=
  ∀ {s : Cpu} {u : Registers} {m : RAM}
    {idx total width available left fuel work log base : Nat}
    {lookup : Nat → Option Zstd.Code} {input : ByteArray} (old : ByteArray),
    let r := site.view u
    Link.AtPC Verifier.text domain s fuel site.entry u m →
    CodeTable domain m (r 18) work lookup log →
    Cursor domain m (r 9) idx total width available left →
    PartSpace domain r m work base input idx left (min (r 8) available) →
    site.ready u m → r 17 = available → 0 < available → 0 < r 8 → r 8 < 2^31 →
    Visit site domain s u m old idx total width available left
      (partRead lookup log input left old (r 8) available)

def Traverse (site : Site) (domain : Nat → Prop) (s : Cpu) (u : Registers) (m : RAM)
    (work lo hi : Nat) (tree : Zstd.Huffman) (width : Nat) (old : ByteArray)
    (result : Option (ByteArray × List Segment)) : Prop :=
  let r := site.view u
  ∃ k v a, site.kept u v ∧ Untouched (r 9) (r 10) (r 8) m a ∧
    match result with
    | none => site.failed v ∧ Link.AtPC Verifier.text domain s k site.reject v a
    | some (out,rest) => site.ok v ∧ Appended old out a (r 10) (r 8) ∧
        (∃ j, Queue domain a (r 9) (r 18) work lo hi tree j width rest) ∧
        Link.AtPC Verifier.text domain s k site.accept v a

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Emit
