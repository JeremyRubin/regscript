import Zstd.Build.Direct

/-! In RLE mode the literal-length table has one row. An absent byte
    fails before the cursor advances. An out-of-range byte fails after
    advancing it. Both rejections return through the enclosing decoder. -/
namespace RegScript.RV64.SailProof.ZstdOp

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {domain : Nat → Prop} {s : Cpu} {v w u t : Registers} {m a : RAM} {pc : Nat}

namespace Block

private theorem readAway {n p size addr val : Nat}
    (away : p+n ≤ addr ∨ addr+size ≤ p) :
    readLE (storeLE m size addr val) n p = readLE m n p :=
  read_same _ _ (fun i lo hi => store_outside _ _ _ _ _ (by omega))

private theorem singleRow (call : FirstTable w m t ZstdPC.block) (space : FirstStorage domain w m)
    (valid : llSymbol w m < 36) :
    Build.TableAt (readLE m 8 (w 10)) (installedLL w t m) ⟨0,#[⟨0,llSymbol w m,0⟩]⟩ ∧
      readLE (installedLL w t m) 4 (w 10+12) = 0 := by
  have := space.work
  simp only [installedLL,Table.installed,Table.logAddress,call.state,call.ll,call.table,
    Nat.zero_mul,Nat.add_zero]
  refine ⟨⟨rfl,?_⟩,read_store _ _ _ _ (by decide)⟩
  intro i e found
  have idx := (Array.getElem?_eq_some_iff.mp found).choose
  change i < 1 at idx
  have : i = 0 := by omega
  subst i
  have eq : e = ⟨0,llSymbol w m,0⟩ := Option.some.inj found.symm
  subst e
  simp only [Nat.mul_zero,Nat.add_zero]
  refine ⟨?_,?_,?_⟩
  · rw [readAway,readAway,readAway,read_store] <;> omega
  · rw [readAway,readAway,read_store] <;> omega
  rw [readAway,read_store] <;> omega

private theorem singleCursor (call : FirstTable w m t ZstdPC.block) (input : Input domain w)
    (space : FirstStorage domain w m) (more : modeIndex w m+1 < w 12) :
    readLE (installedLL w t m) 8 (sp w+192) = w 11+w 12-(symbolLeft w m-1) ∧
      readLE (installedLL w t m) 8 (sp w+200) = symbolLeft w m-1 := by
  have := input.top
  have := input.range
  have := space.frame
  have := space.above
  have ptr : symbolPtr w m + 1 = w 11+w 12-(symbolLeft w m-1) := by
    unfold symbolPtr symbolLeft
    omega
  simp only [installedLL,Table.installed,Table.logAddress,call.state,call.ll,call.table,
    Nat.zero_mul,Nat.add_zero,consumedLL,Table.taken,call.data]
  constructor
  · rw [readAway,readAway,readAway,readAway,readAway,read_store,ptr] <;>
      first | omega | unfold symbolPtr; omega
  rw [readAway,readAway,readAway,readAway,read_store] <;>
    first | omega | unfold symbolLeft; omega

private theorem singleKept (call : FirstTable w m t ZstdPC.block) (input : Input domain w)
    (space : FirstStorage domain w m) : FirstKept w m (installedLL w t m) := by
  apply FirstKept.ofCaller input space
  intro i _ cursor log out
  simp only [installedLL,Table.installed,Table.logAddress,call.state,call.ll,call.table,
    Nat.zero_mul,Nat.add_zero]
  repeat rw [store_outside _ _ _ _ _ (by omega)]
  exact Table.taken.keep (by rw [call.data]; omega)

private theorem singleTable (hit : Link.AtPC text domain s 240 ZstdPC.table t (tableRAM w m))
    (input : Input domain w) (link : w 1 = address pc) (call : FirstTable w m t ZstdPC.block)
    (layout : FirstLayout domain w m) (mode : modeByte w m/64 = 1)
    (present : modeIndex w m < w 12) :
    if (llInput w m).size = 0 ∨ 36 ≤ llSymbol w m then Rejected domain s 240 pc w m
    else FirstReturn domain w t m pc
      (some (⟨0,#[⟨0,llSymbol w m,0⟩]⟩,(llInput w m).extract 1 (llInput w m).size)) s := by
  rw [llInput.size]
  by_cases empty : symbolLeft w m = 0
  · rw [if_pos (.inl empty)]
    exact zstdFirstMissing hit input link call mode (by unfold symbolLeft at empty; omega)
  have more : modeIndex w m+1 < w 12 := by unfold symbolLeft at empty; omega
  have span : 0x1100 ≤ rodata.length := by decide +kernel
  have base : dataAddress = 0x1b658 := rfl
  have := layout.away
  have := layout.space.dest
  have run := zstdFirstSymbol hit input link call mode more layout.rom (by omega)
    layout.space.frame layout.space.bound layout.space.above (by omega)
  split at run
  · next valid =>
    rw [if_neg (by omega)]
    obtain ⟨r,kept,ok,done⟩ := run
    obtain ⟨rows,log⟩ := singleRow call layout.space valid
    obtain ⟨ptr,len⟩ := singleCursor call input layout.space more
    exact ⟨240+28,r,_,symbolLeft w m-1,kept,ok,done,rows,log,by omega,ptr,len,
      by rw [show symbolLeft w m-(symbolLeft w m-1) = 1 by omega],singleKept call input layout.space⟩
  rw [if_pos (by omega)]
  obtain ⟨r,same,status,back⟩ := run
  refine ⟨r,_,same,status,?_,back.weaken 31⟩
  intro i away
  have := input.top
  exact (Table.taken.keep (by rw [call.data]; omega)).trans
    ((tableRAM.scratch w m).outside input.space i away)

end Block

theorem DirectFirst.symbol (ctx : DirectFirst domain v m w u t a)
    (h : DirectEntry domain v) (link : v 1 = address pc)
    (hit : Link.AtPC text domain s 240 ZstdPC.table t (Block.tableRAM u (frameRAM v a)))
    (mode : Block.modeByte u (frameRAM v a)/64 = 1) :
    let input := Block.llInput u (frameRAM v a)
    let sym := Block.llSymbol u (frameRAM v a)
    DirectFseResult domain v m pc
      (if input.size = 0 ∨ 36 ≤ sym then none
       else some (⟨0,#[⟨0,sym,0⟩]⟩,input.extract 1 input.size)) s := by
  have run := Block.singleTable hit ctx.input ctx.call.link ctx.first ctx.layout mode ctx.present
  dsimp only
  split
  · next bad =>
    rw [if_pos bad] at run
    exact ⟨_,Block.rejectedDirect h link ctx.args ctx.frame ctx.call run⟩
  next ok =>
    rw [if_neg ok] at run
    exact ctx.finish h link run

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp
