import Zstd.Sequence.Modes
import Zstd.Sequence.Rows
import Zstd.Sequence.Context

/-! Mode three uses the previous table for this alphabet and leaves
    the input cursor untouched. The other two alphabets may already
    have been replaced. Only their own rows and logs are mutable. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def Table.withPrior (parse : Table.Parser) (previous : Nat → Option Zstd.Table) :
    Table.Parser := fun index mode input =>
  match previous index with
  | none => parse index mode input
  | some table => if mode = 3 then some (table,input) else parse index mode input

namespace Block

inductive Available (u : Registers) (work : Nat) (a : RAM) (i : Nat) : Option Zstd.Table → Prop
  | empty (flag : readLE a 1 (u 10+36) = 0) : Available u work a i none
  | saved {table : Zstd.Table} (flag : readLE a 1 (u 10+36) = 1)
      (row : Installed u work a i table) : Available u work a i (some table)

variable {domain : Nat → Prop} {u r : Registers} {m a z : RAM} {s : Cpu}
  {work i j fuel pc : Nat} {input : ByteArray} {setup : TableSetup u m}
  {table : Zstd.Table} {prior : Option Zstd.Table}

theorem Available.atCursor (saved : Available u work m i prior) (h : Region domain u m work)
    (cursor : TableSetup u m) : Available u work cursor.ram i prior := by
  have := h.frame
  have := h.above
  have flag : readLE cursor.ram 1 (u 10+36) = readLE m 1 (u 10+36) :=
    read_same _ _ fun p lo _ => cursor.outside h.input.space p (.inr (by omega))
  cases saved with
  | empty e => exact .empty (flag.trans e)
  | saved e rows =>
    refine .saved (flag.trans e) (rows.congr ?_ ?_)
    · intro p lo _
      unfold tableLog at lo
      exact cursor.outside h.input.space p (.inr (by omega))
    exact fun p lo _ => cursor.outside h.input.space p (.inr (by omega))

theorem Available.keep (saved : Available u work a i prior) (h : Region domain u m work)
    (dst : Destination u r work j) (valid : i < 3) (sel : j < 3) (ne : i ≠ j)
    (keep : Table.Kept r a z) : Available u work z i prior := by
  have flag : readLE z 1 (u 10+36) = readLE a 1 (u 10+36) := by
    have := h.input.top
    have := h.frame
    have := h.above
    rw [Table.Kept,dst.stack,dst.data,Table.logAddress,dst.state,dst.table,dst.kind] at keep
    exact read_same _ _ fun p lo hi =>
      keep p (.inr (by omega)) (.inr (by omega)) (.inr (by omega)) (.inl (by omega))
  cases saved with
  | empty e => exact .empty (flag.trans e)
  | saved e rows => exact .saved (flag.trans e) (rows.keep h dst valid sel ne keep)

private theorem Destination.repeat (dst : Destination u r work i) (h : Region domain u m work)
    (on : readLE a 1 (u 10+36) = 1) (row : Installed u work a i table)
    (cur : Cursor u a input) (link : r 1 = address pc) (mode : r 14 = 3)
    (hit : Link.AtPC text domain s fuel ZstdPC.table r a) :
    Table.Result domain r a pc input (some (table,input)) s := by
  have := h.above
  have := h.dest
  obtain ⟨v,same,status,go⟩ := zstd_sequence_table.repeatTable verifier_image hit link mode
    (by rw [dst.state]; omega)
    (by rw [dst.state]; exact fun p lo hi => h.header p (by omega) (by omega))
  rw [dst.state,on] at status
  refine ⟨_,v,a,same,go,fun _ _ _ _ _ => rfl,status,?_,?_,?_,Nat.le_refl _,?_,?_,?_⟩
  · rw [dst.table]; exact row.rows
  · rw [Table.logAddress,dst.state,dst.kind]; exact row.log
  · rw [dst.kind]; exact row.limit
  · rw [Nat.sub_self,ByteArray.extract_zero_size]
  · rw [Nat.add_sub_cancel]; rfl
  rw [dst.data]; exact cur.len

theorem Destination.execute (dst : Destination u r work i) (h : Region domain u m work)
    {parse : Table.Parser} (run : Table.Executes parse) (previous : Nat → Option Zstd.Table)
    (saved : Available u work a i (previous i)) (idx : i < 3)
    (stable : Stable u m work a setup) (cur : Cursor u a input)
    (link : r 1 = address pc) (mode : r 14 < 4) (hit : Link.AtPC text domain s fuel ZstdPC.table r a) :
    Link.ThroughFills text domain (Table.Result domain r a pc input
      (Table.withPrior parse previous i (r 14) input)) s := by
  have simple (fresh : r 14 = 3 → readLE a 1 (u 10+36) = 0) :
      Link.ThroughFills text domain (Table.Result domain r a pc input (parse i (r 14) input)) s := by
    have call := run (dst.site h idx stable cur fresh hit) link mode hit
    rw [dst.kind] at call
    exact call
  unfold Table.withPrior
  generalize previous i = x at saved ⊢
  cases saved with
  | empty e => exact simple fun _ => e
  | saved e rows =>
    dsimp only
    split
    · exact .done (dst.repeat h e rows cur link (by assumption) hit)
    exact simple fun eq => by contradiction

end Block

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
