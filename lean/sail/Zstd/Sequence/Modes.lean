import Zstd.Sequence.Compressed
import Zstd.Sequence.Predefined
import Zstd.Sequence.Symbol

/-! The decoder supplies the alphabet number and the two-bit mode
    separately. The comparison to seqTable is discharged alongside the
    Lake decoder modules in CheckSailImage. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

abbrev Table.Parser := Nat → Nat → ByteArray → Option (Zstd.Table × ByteArray)

def Table.Executes (parse : Table.Parser) : Prop :=
  ∀ {domain : Nat → Prop} {s : Cpu} {fuel pc : Nat} {r : Registers} {a : RAM} {input : ByteArray},
    Table.Site domain r a input → r 1 = address pc → r 14 < 4 →
    Link.AtPC text domain s fuel ZstdPC.table r a →
    Link.ThroughFills text domain (Table.Result domain r a pc input (parse (r 13) (r 14) input)) s

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
