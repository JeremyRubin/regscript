import Zstd.Build.Return
import ZstdFseFirst

/-! The compressed literal-length table uses the original bytes just
    after the mode byte. The block's saved registers must survive both
    the reader's writes and the nested table builder. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

def llInput (w : Registers) (m : RAM) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (symbolLeft w m) => m (symbolPtr w m + i.val)⟩

/-- The input, Frame and workspace reside above the block stack. The
    reader and builder share the next 320 bytes below the block frame. -/
structure FirstStorage (domain : Nat → Prop) (w : Registers) (m : RAM) : Prop where
  room : 320 ≤ sp w
  stack : Mapped domain 320 (sp w-320)
  source : w 2 ≤ w 11
  frame : w 2 ≤ w 10
  header : Mapped domain 16 (w 10)
  bound : w 10 + 16 ≤ 2^64
  above : w 2 ≤ readLE m 8 (w 10)
  table : Mapped domain 2048 (readLE m 8 (w 10))
  dest : readLE m 8 (w 10) + 2048 + 3 < 2^64
  work : w 10+16 ≤ readLE m 8 (w 10) ∨ readLE m 8 (w 10)+2048 ≤ w 10
  separate : readLE m 8 (w 10)+2048 ≤ w 11 ∨ w 11+w 12 ≤ readLE m 8 (w 10)
  away : w 10+16 ≤ w 11 ∨ w 11+w 12 ≤ w 10

structure FirstReader (domain : Nat → Prop) (w : Registers) (m : RAM) (u : Registers) : Prop where
  reader : Fse.ReaderInput domain u (tableRAM w m)
  storage : Fse.Storage domain u (tableRAM w m)
  maxLog : u 13 = 9
  alphabet : u 14 = 36
  nonnull : Fse.size u (tableRAM w m) ≠ 0 → Fse.src u (tableRAM w m) ≠ 0
  len : Fse.size u (tableRAM w m) = (llInput w m).size
  bytes : ∀ i, i < (llInput w m).size →
    (tableRAM w m (Fse.src u (tableRAM w m) + i)).toNat = Zstd.byteAt (llInput w m) i

variable {domain : Nat → Prop} {w t u : Registers} {m b : RAM} {s : Cpu} {fuel pc : Nat}

theorem llInput.size (w : Registers) (m : RAM) : (llInput w m).size = symbolLeft w m := by
  simp [llInput,ByteArray.size]

theorem llInput.byte (w : Registers) (m : RAM) (i : Nat) (inside : i < (llInput w m).size) :
    Zstd.byteAt (llInput w m) i = (m (symbolPtr w m + i)).toNat := by
  rw [Zstd.byteAt,getElem?_pos _ i inside]
  simp [llInput,ByteArray.getElem_eq_getElem_data]

theorem FirstTable.readerSetup (call : FirstTable w m t ZstdPC.block) (h : Input domain w)
    (args : Table.ReaderCall t u) (hit : Link.AtPC text domain s fuel ZstdPC.readFse u (tableRAM w m))
    (present : modeIndex w m < w 12) (space : FirstStorage domain w m) :
    FirstReader domain w m u := by
  have base : u 2 = sp w := (args.kept 2 rfl).trans call.stack
  have out : u 12 = w 10+12 := by rw [args.log,Table.logAddress,call.state,call.ll]
  have cursor := args.input.trans call.data
  have dst := args.table.trans call.table
  have depth : u 13 = 9 := by rw [args.max,call.ll]; rfl
  have count : u 14 = 36 := by rw [args.size,call.ll]; rfl
  have := space.room
  have := space.source
  have := space.frame
  have := space.above
  have := h.top
  have stack : Mapped domain 208 (sp w-208) := fun i lo hi => space.stack i (by omega) (by omega)
  have stackB : Mapped domain 112 (u 2-320) := fun i lo hi => space.stack i (by omega) (by omega)
  obtain ⟨ptr,len⟩ := call.readerCursor h args present
  have pos : symbolPtr w m ≠ 0 := Nat.succ_ne_zero _
  refine ⟨call.fseInput h args hit present (by omega) stack space.frame (.inl space.source),
    ?_,depth,count,fun _ => ptr ▸ pos,len.trans (llInput.size w m).symm,?_⟩
  · have := space.bound
    have := space.work
    have := space.separate
    have := space.away
    have endPtr : symbolPtr w m + symbolLeft w m = w 11+w 12 := by
      unfold symbolPtr symbolLeft; omega
    have start : w 11 ≤ symbolPtr w m := by unfold symbolPtr; omega
    have dest : u 11 + 4 * 2^(u 13) = readLE m 8 (w 10)+2048 := by rw [depth,dst]
    refine ⟨⟨by omega,stackB,by omega,?_,?_,by omega,by omega⟩,
      (fun i lo hi => space.header i (by omega) (by omega)),by omega,
      by omega,by omega,by omega,by omega,by omega⟩
    · rw [depth,dst]
      exact space.table
    rw [dest]
    exact space.dest
  intro i inside
  rw [ptr,llInput.byte w m i inside]
  have start : w 11 ≤ symbolPtr w m := by unfold symbolPtr; omega
  rw [(tableRAM.scratch w m).outside h.space _ (.inr (by omega))]

/-- The only changes visible to the block are its input cursor, the
    four-byte LL log and the LL table. This preserves the mode byte
    used by the following offset and match-length table calls. -/
structure FirstKept (w : Registers) (m b : RAM) : Prop where
  caller : ∀ i, sp w ≤ i → (i < sp w+192 ∨ sp w+208 ≤ i) →
    (i < w 10+12 ∨ w 10+16 ≤ i) →
    (i < readLE m 8 (w 10) ∨ readLE m 8 (w 10)+2048 ≤ i) → b i = tableRAM w m i
  input : ∀ i, w 11 ≤ i → i < w 11+w 12 → b i = m i
  work : readLE b 8 (w 10) = readLE m 8 (w 10)

def FirstReturn (domain : Nat → Prop) (w t : Registers) (m : RAM) (pc : Nat)
    (decoded : Option (Zstd.Table × ByteArray)) (back : Cpu) : Prop :=
  match decoded with
  | none => ∃ n b, Fse.Returned domain back n pc w b 0 ∧
      readLE b 8 (sp w+192) = symbolPtr w m ∧ readLE b 8 (sp w+200) = symbolLeft w m ∧
      (∀ i, sp w ≤ i → (i < w 10+12 ∨ w 10+16 ≤ i) → b i = tableRAM w m i)
  | some (table,rest) => ∃ n v b left, Preserved t v ∧ v 10 = 1 ∧
      Link.AtPC text domain back n (ZstdPC.block+166) v b ∧
      Build.TableAt (readLE m 8 (w 10)) b table ∧ readLE b 4 (w 10+12) = table.log ∧
      left < symbolLeft w m ∧ readLE b 8 (sp w+192) = w 11+w 12-left ∧
      readLE b 8 (sp w+200) = left ∧
      rest = (llInput w m).extract (symbolLeft w m-left) (symbolLeft w m) ∧ FirstKept w m b

theorem FirstKept.ofCaller (h : Input domain w) (space : FirstStorage domain w m)
    (hold : ∀ i, sp w ≤ i → (i < sp w+192 ∨ sp w+208 ≤ i) →
      (i < w 10+12 ∨ w 10+16 ≤ i) →
      (i < readLE m 8 (w 10) ∨ readLE m 8 (w 10)+2048 ≤ i) → b i = tableRAM w m i) :
    FirstKept w m b := by
  have := h.top
  have := space.source
  have := space.frame
  have := space.away
  have := space.work
  have := space.separate
  have orig (i : Nat) (above : w 2 ≤ i) (log : i < w 10+12 ∨ w 10+16 ≤ i)
      (table : i < readLE m 8 (w 10) ∨ readLE m 8 (w 10)+2048 ≤ i) : b i = m i :=
    (hold i (by omega) (by omega) log table).trans
      ((tableRAM.scratch w m).outside h.space i (.inr above))
  refine ⟨hold,fun i lo hi => orig i (by omega) (by omega) (by omega),?_⟩
  exact read_same _ _ (fun i lo hi => orig i (by omega) (by omega) (by omega))

theorem FirstTable.readerReturn {decoded : Option (Zstd.Table × ByteArray)}
    (call : FirstTable w m t ZstdPC.block) (h : Input domain w) (link : w 1 = address pc)
    (args : Table.ReaderCall t u) (present : modeIndex w m < w 12)
    (space : FirstStorage domain w m)
    (back : Fse.ReaderReturn domain u (tableRAM w m) (ZstdPC.block+165) (llInput w m) decoded s) :
    FirstReturn domain w t m pc decoded s := by
  have base : u 2 = sp w := (args.kept 2 rfl).trans call.stack
  have out : u 12 = w 10+12 := by rw [args.log,Table.logAddress,call.state,call.ll]
  have cursor := args.input.trans call.data
  have := space.frame
  have := space.above
  unfold Fse.ReaderReturn at back
  unfold FirstReturn
  cases decoded with
  | none =>
    obtain ⟨n,b,⟨r,same,status,done⟩,_,stable⟩ := back
    rw [base,out] at stable
    have preserve (i : Nat) (lo : sp w+744 ≤ i) (hi : i < w 2) :
        b i = tableRAM w m i := stable i (by omega) (by omega)
    have fail := zstdBlockAfterFirstTable h link call (args.kept.trans same) preserve done
    rw [if_pos status] at fail
    obtain ⟨ptr,len⟩ := tableRAM.input h present
    have := h.top
    refine ⟨n+18,b,fail,?_,?_,fun i lo => stable i (.inr lo)⟩
    · exact (read_same _ _ (fun i lo hi => stable i (by omega) (by omega))).trans ptr
    exact (read_same _ _ (fun i lo hi => stable i (by omega) (by omega))).trans len
  | some pair =>
    obtain ⟨table,rest⟩ := pair
    obtain ⟨left,tail,n,v,⟨r,same,status,done⟩,entries,depth,_,smaller,next,len,_,stable⟩ := back
    have dst := args.table.trans call.table
    have limit : u 13 = 9 := by rw [args.max,call.ll]; rfl
    rw [base,cursor,out,dst,limit] at stable
    have preserved : FirstKept w m v := FirstKept.ofCaller h space (fun i lo => stable i (.inr lo))
    have preserve (i : Nat) (lo : sp w+744 ≤ i) (hi : i < w 2) :
        v i = tableRAM w m i := preserved.caller i (by omega) (by omega) (by omega) (by omega)
    have resume := zstdBlockAfterFirstTable h link call (args.kept.trans same) preserve done
    rw [if_neg (by omega)] at resume
    obtain ⟨ptr,size⟩ := call.readerCursor h args present
    have endPtr : symbolPtr w m + symbolLeft w m = w 11+w 12 := by
      unfold symbolPtr symbolLeft; omega
    rw [cursor,ptr,size,endPtr] at next
    rw [cursor] at len
    rw [size] at smaller
    rw [out] at depth
    rw [dst] at entries
    rw [llInput.size] at tail
    exact ⟨n+1,r,v,left,args.kept.trans same,status,resume,entries,depth,
      smaller,next,len,tail,preserved⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
