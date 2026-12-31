import ZstdFseRun
import ZstdFseReader

/-! Compressed literal-length tables enter read_fse through the linked
  tail call in sequence_table. A late error must return through the
  block's own spill slots even after writing the log and frequencies. -/
namespace RegScript.RV64.SailProof.ZstdOp.Block

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 250000

variable {domain : Nat → Prop} {s : Cpu} {w t u r z : Registers} {m b : RAM} {fuel pc : Nat}

theorem FirstTable.fseInput (call : FirstTable w m t ZstdPC.block) (input : Input domain w)
    (args : Table.ReaderCall t u) (hit : Link.AtPC text domain s fuel ZstdPC.readFse u (tableRAM w m))
    (present : modeIndex w m < w 12) (room : 208 ≤ sp w)
    (stack : Mapped domain 208 (sp w-208)) (above : w 2 ≤ w 10)
    (source : w 2 ≤ w 11 ∨ w 11+w 12 ≤ sp w-208) :
    Fse.ReaderInput domain u (tableRAM w m) := by
  have frame := call.readerInput input args hit room stack
  have base : u 2 = sp w := (args.kept 2 rfl).trans call.stack
  have out : u 12 = w 10+12 := by rw [args.log, Table.logAddress, call.state, call.ll]
  have := input.top
  have := input.range
  obtain ⟨ptr,size⟩ := call.readerCursor input args present
  unfold symbolPtr at ptr
  unfold symbolLeft at size
  refine ⟨frame, ?_, ?_, by omega, by omega, ?_, ?_⟩
  · rw [args.max, call.ll]; decide
  · rw [args.size, call.ll]; decide
  · exact fun i lo hi => input.source i (by omega) (by omega)
  unfold Fse.sp
  omega

/-- The builder sees the block's original work table and the decoded
  log. Its updated cursor covers the remaining bytes through the end of
  the compressed block. -/
structure FirstFseBuild (domain : Nat → Prop) (w : Registers) (m : RAM)
    (u r z : Registers) (b : RAM) : Prop where
  reader : Fse.BuilderInput domain u (tableRAM w m) r z b
  table : Fse.buildRegs z ZstdPC.readFse 10 = readLE m 8 (w 10)
  limit : llSymbol w m % 16 ≤ 4
  depth : Fse.buildRegs z ZstdPC.readFse 11 = llSymbol w m % 16 + 5
  localTable : Fse.buildRegs z ZstdPC.readFse 12 = sp w-208+14
  count : 2 ≤ Fse.buildRegs z ZstdPC.readFse 13 ∧ Fse.buildRegs z ZstdPC.readFse 13 ≤ 36
  next : readLE (Fse.committedInput z b) 8 (sp w+192) = z 21
  left : readLE (Fse.committedInput z b) 8 (sp w+200) = z 9
  consumed : symbolPtr w m < z 21
  endPtr : z 21 + z 9 = w 11 + w 12

private theorem FirstTable.build (call : FirstTable w m t ZstdPC.block) (input : Input domain w)
    (args : Table.ReaderCall t u) (present : modeIndex w m < w 12)
    (source : w 2 ≤ w 11 ∨ w 11+w 12 ≤ sp w-208) (nonempty : symbolLeft w m ≠ 0)
    (limit : llSymbol w m % 16 ≤ 4) (build : Fse.BuilderInput domain u (tableRAM w m) r z b) :
    FirstFseBuild domain w m u r z b := by
  obtain ⟨ptr,size⟩ := call.readerCursor input args present
  obtain ⟨table,depth,localTable,_,_,low,high⟩ := build.args
  obtain ⟨next,left,consumed,endPtr⟩ := build.cursor
  have base : u 2 = sp w := (args.kept 2 rfl).trans call.stack
  rw [ptr,size] at endPtr
  rw [ptr] at consumed
  rw [args.input,call.data] at next left
  rw [Fse.log,llByte input ptr source nonempty] at depth
  have localBase := localTable.trans (congrArg (fun x : Nat => x-208+14) base)
  rw [args.size,call.ll] at high
  refine ⟨build, table.trans (args.table.trans call.table), limit, depth, localBase,
    ⟨low,high⟩, next, left, consumed, ?_⟩
  unfold symbolPtr symbolLeft at endPtr
  omega

def FirstFseResult (domain : Nat → Prop) (w : Registers) (m : RAM) (pc : Nat)
    (u : Registers) (back : Cpu) :=
  ∃ n, n ≤ 7254 ∧
    ((∃ b, Fse.Returned domain back (n+18) pc w b 0 ∧
      (∀ i, i < Fse.sp u+14 ∨ Fse.sp u+120 ≤ i → b i = Fse.initRAM u (tableRAM w m) i) ∧
      Fse.LateFailure domain u (tableRAM w m)) ∨
    ∃ r z b, FirstFseBuild domain w m u r z b ∧
      Link.AtPC text domain back n ZstdPC.buildFse (Fse.buildRegs z ZstdPC.readFse) (Fse.committedInput z b))

private theorem FirstTable.finishFse (call : FirstTable w m t ZstdPC.block)
    (input : Input domain w) (link : w 1 = address pc) (args : Table.ReaderCall t u)
    (h : Fse.ReaderInput domain u (tableRAM w m)) (above : w 2 ≤ w 10)
    (source : w 2 ≤ w 11 ∨ w 11+w 12 ≤ sp w-208) (present : modeIndex w m < w 12)
    (nonempty : symbolLeft w m ≠ 0) (limit : llSymbol w m % 16 ≤ 4)
    (late : Fse.LateResult domain u (tableRAM w m) (ZstdPC.block+165) s) :
    FirstFseResult domain w m pc u s := by
  obtain ⟨n,bound,⟨b,⟨v,same,status,done⟩,keep,failAt⟩ | ⟨r,z,b,build,hit⟩⟩ := late
  · have base : u 2 = sp w := (args.kept 2 rfl).trans call.stack
    have out : u 12 = w 10+12 := by rw [args.log, Table.logAddress, call.state, call.ll]
    have := h.frame.top
    have intact (i : Nat) (lo : sp w+744 ≤ i) (hi : i < w 2) : b i = tableRAM w m i := by
      rw [keep i (.inr (by omega)), Fse.initRAM.keep _ _ _ (.inr (by omega)) (.inl (by omega))]
      exact Fse.saved.outside h.frame i (.inr (by omega))
    have fail := zstdBlockAfterFirstTable input link call (args.kept.trans same) intact done
    rw [if_pos status] at fail
    exact ⟨n,bound,.inl ⟨b,fail,keep,failAt⟩⟩
  exact ⟨n,bound,.inr ⟨r,z,b,call.build input args present source nonempty limit build,hit⟩⟩

private theorem readWithTest {a : RAM} {test : Prop} [Decidable test]
    (h : Fse.ReaderInput domain u a) (hit : Link.AtPC text domain s fuel ZstdPC.readFse u a)
    (link : u 1 = address pc)
    (invalid : (Fse.size u a = 0 ∨ Fse.src u a = 0 ∨ u 13 < Fse.log u a) ↔ test) :
    if test then Fse.Rejected domain s fuel pc u a
    else Link.ThroughFills text domain (Fse.LateResult domain u a pc) s := by
  have run := Fse.zstdReadFse h hit link
  split
  · rw [if_pos (invalid.mpr (by assumption))] at run
    exact run
  rw [if_neg (mt invalid.mp (by assumption))] at run
  exact run

theorem zstdFirstFseRead (hit : Link.AtPC text domain s fuel ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t ZstdPC.block)
    (mode : modeByte w m/64 = 2) (bound : w 10+12 < 2^64)
    (rom : Link.Rodata domain dataAddress rodata m)
    (away : dataAddress+rodata.length ≤ sp w ∨ w 2 ≤ dataAddress)
    (present : modeIndex w m < w 12) (room : 208 ≤ sp w)
    (stack : Mapped domain 208 (sp w-208)) (above : w 2 ≤ w 10)
    (source : w 2 ≤ w 11 ∨ w 11+w 12 ≤ sp w-208) :
    ∃ u, Table.ReaderCall t u ∧ Fse.ReaderInput domain u (tableRAM w m) ∧
      if symbolLeft w m = 0 ∨ llSymbol w m%16 > 4 then
        Fse.Returned domain s (fuel+73) pc w (Fse.saved u (tableRAM w m)) 0
      else Link.ThroughFills text domain (FirstFseResult domain w m pc u) s := by
  obtain ⟨u,args,ret,reader⟩ := zstdFirstReader hit input call mode bound rom away
  have h := call.fseInput input args reader present room stack above source
  obtain ⟨ptr,size⟩ := call.readerCursor input args present
  have limit : u 13 = 9 := by rw [args.max, call.ll]; rfl
  have nz : symbolPtr w m ≠ 0 := Nat.succ_ne_zero _
  have invalid : (Fse.size u (tableRAM w m) = 0 ∨ Fse.src u (tableRAM w m) = 0 ∨
      u 13 < Fse.log u (tableRAM w m)) ↔ symbolLeft w m = 0 ∨ llSymbol w m%16 > 4 := by
    rw [ptr,size,limit]
    by_cases empty : symbolLeft w m = 0
    · simp [empty]
    rw [Fse.log,llByte input ptr source empty]
    omega
  have run := readWithTest h reader ret invalid
  refine ⟨u,args,h,?_⟩
  split at run
  · rw [if_pos (by assumption)]
    exact call.readerRejected input link args h.frame run
  rw [if_neg (by assumption)]
  apply run.map
  intro _ late
  exact call.finishFse input link args h above source present (by omega) (by omega) late

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block
