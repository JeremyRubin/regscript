import Zstd.Sequence.Site
import Zstd.Build.Direct
import ZstdTableReuse

/-! The three FSE tables share one 5,120-byte region. During table
    parsing the only other caller-owned writes are to its input cursor
    and the three log words in the frame. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure TablesStorage (domain : Nat → Prop) (v : Registers) (m : RAM) : Prop where
  room : 1168 ≤ inner v
  stack : Mapped domain 1168 (inner v-1168)
  above : v 2 ≤ v 10
  table : Mapped domain 5120 (v 10)
  dest : v 10+5120+3 < 2^64
  separate : v 10+5120 ≤ v 11 ∨ v 11+v 12 ≤ v 10
  rom : Link.Rodata domain dataAddress rodata m
  below : dataAddress+rodata.length ≤ inner v-1168

namespace Block

def tableOffset (index : Nat) := if index = 0 then 0 else if index = 1 then 2048 else 3072

def tableLog (u : Registers) (index : Nat) := u 10 + index * 4 + 12

theorem tableBounds {index : Nat} (ok : index < 3) :
    tableOffset index + Table.capacity index ≤ 5120 := by
  have cases : index = 0 ∨ index = 1 ∨ index = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

structure Region (domain : Nat → Prop) (u : Registers) (m : RAM) (work : Nat) : Prop where
  input : Input domain u
  room : 320 ≤ sp u
  stack : Mapped domain 320 (sp u-320)
  rom : Link.Rodata domain dataAddress rodata m
  below : dataAddress+rodata.length ≤ sp u-320
  frame : u 2 ≤ u 10
  header : Mapped domain 37 (u 10)
  fresh : readLE m 1 (u 10+36) = 0
  base : readLE m 8 (u 10) = work
  above : u 10+37 ≤ work
  table : Mapped domain 5120 work
  dest : work+5120+3 < 2^64
  data : u 10+37 ≤ u 11
  separate : work+5120 ≤ u 11 ∨ u 11+u 12 ≤ work

/-- The sequence tables start with a suffix cursor and a saved mode
    byte offset. The preceding literal parser determines the cursor RAM. -/
structure TableSetup (u : Registers) (m : RAM) where
  ram : RAM
  offset : Nat
  count : Nat
  literals : Nat
  outside : 848 ≤ u 2 → ∀ p, p < sp u ∨ u 2 ≤ p → ram p = m p

def TableSetup.plain (u : Registers) (m : RAM) : TableSetup u m :=
  ⟨tableRAM u m,modeIndex u m,sequenceCount u m,literalCount u m,(tableRAM.scratch u m).outside⟩

def Stable (u : Registers) (m : RAM) (work : Nat) (z : RAM)
    (setup : TableSetup u m := .plain u m) : Prop :=
  ∀ i, (i < sp u-320 ∨ sp u ≤ i) → (i < sp u+192 ∨ sp u+208 ≤ i) →
    (i < u 10+12 ∨ u 10+24 ≤ i) → (i < work ∨ work+5120 ≤ i) →
    z i = setup.ram i

structure Cursor (u : Registers) (m : RAM) (input : ByteArray) : Prop where
  bound : input.size ≤ u 12
  ptr : readLE m 8 (sp u+192) = u 11+u 12 - input.size
  len : readLE m 8 (sp u+200) = input.size
  bytes : ∀ i, i < input.size → (m (u 11+u 12 - input.size + i)).toNat = Zstd.byteAt input i

structure Installed (u : Registers) (work : Nat) (z : RAM) (index : Nat) (table : Zstd.Table) : Prop where
  rows : Build.TableAt (work + tableOffset index) z table
  log : readLE z 4 (tableLog u index) = table.log
  limit : table.log ≤ Table.maxLog index

structure Destination (u r : Registers) (work index : Nat) : Prop extends Fixed u r where
  state : r 10 = u 10
  data : r 11 = sp u+192
  table : r 12 = work + tableOffset index
  kind : r 13 = index

end Block

variable {domain : Nat → Prop} {v w u t : Registers} {m a : RAM}

theorem TablesStorage.first (h : TablesStorage domain v m) : DirectStorage domain v m := by
  have := h.dest
  have := h.separate
  exact ⟨h.room,h.stack,h.above,fun i lo hi => h.table i lo (by omega),by omega,by omega,
    h.rom,h.below⟩

theorem DirectFirst.region (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (space : TablesStorage domain v m) (data : v 2 ≤ v 11)
    (start : v 11 ≤ u 11) :
    Block.Region domain u (frameRAM v a) (v 10) := by
  have := h.innerTop
  have := h.top
  have := space.above
  have := space.separate
  have := ctx.call.state
  have := ctx.call.sp
  have := ctx.endPtr
  have := ctx.input.top
  refine ⟨ctx.input,ctx.layout.space.room,ctx.layout.space.stack,ctx.layout.rom,
    by have := space.below; omega,ctx.layout.space.frame,?_,?_,?_,by omega,space.table,
    space.dest,?_,?_⟩
  · exact fun i lo hi => h.localStack i (by omega) (by omega)
  · rw [ctx.call.state]; exact Block.noPreviousTable _ _
  · rw [ctx.call.state]; exact frameRAM.work h.toEntry a
  all_goals omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
