import Zstd.Sequence.Tables

/-! A coded literal block joins the same LL, OF, ML table sequence
    with the mode byte saved at an offset into the original block.
    The unread input is the exact suffix after that byte. -/

namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

open Verifier

def setup (u : Registers) (m : RAM) (input : ByteArray) (base n : Nat) : TableSetup u m :=
  ⟨advanced u m input base,base+width input-u 11,number input,n,by
    intro space i away
    have : sp u+848 = u 2 := Nat.sub_add_cancel space
    exact advanced.outside u m input base i (by omega)⟩

variable {domain : Nat → Prop} {s : Cpu} {u v t : Registers} {m : RAM} {input : ByteArray}
  {base n work fuel : Nat} {parse : Table.Parser}

private theorem Entry.suffixCursor (h : Entry domain u v m input base n)
    (above : u 2 ≤ u 11) (lo : u 11 ≤ base) (endPtr : base + input.size = u 11+u 12)
    (present : width input < input.size) :
    Cursor u (advanced u m input base) (suffix input) := by
  have := h.layout.top
  have len : (suffix input).size = input.size-width input-1 := by
    rw [suffix,ByteArray.size_extract]
    omega
  obtain ⟨ptr,size⟩ := advanced.read h present
  refine ⟨by omega,by omega,size,?_⟩
  intro i hi
  have bound : width input+1 + i < input.size := by omega
  rw [advanced.outside _ _ _ _ _ (by omega),
    show u 11+u 12-(suffix input).size + i = base+(width input+1 + i) by omega,
    h.bytes _ bound,Zstd.byteAt,Zstd.byteAt,getElem?_pos input _ bound,
    getElem?_pos (suffix input) _ hi]
  exact congrArg (fun x : UInt8 => x.toNat) (ByteArray.getElem_extract ..).symm

theorem TableCall.tables (call : TableCall u t m (base+width input) n
      (number input) (Sequences.mode input) ZstdPC.block)
    (h : Entry domain u v m input base n) (region : Region domain u m work)
    (lo : u 11 ≤ base) (endPtr : base + input.size = u 11+u 12) (present : width input < input.size)
    {previous : Nat → Option Zstd.Table}
    (prior : ∀ i, i < 3 → Available u work m i (previous i))
    (exec : Table.Executes parse) (hit : Link.AtPC text domain s fuel ZstdPC.table t (advanced u m input base)) :
    Link.ThroughFills text domain (fun back => TablesResult domain u m work
      (readTables (Table.withPrior parse previous) (Sequences.mode input) (suffix input))
      back (setup u m input base n)) s := by
  have := region.frame
  have := region.data
  have pos : u 11 + (setup u m input base n).offset = base+width input := by
    change u 11+(base+width input-u 11) = _
    omega
  refine region.tables exec prior ?_ (by omega) ?_ (h.suffixCursor (by omega) lo endPtr present) hit
  · rw [pos]
    exact call
  rw [pos]
  exact (h.load _ present).2

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
