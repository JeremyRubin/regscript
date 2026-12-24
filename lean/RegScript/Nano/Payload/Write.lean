import RegScript.Nano.Mounted.Row
import RegScript.Nano.Bank.PeekSource
import RegScript.Nano.Bank.Codec

set_option maxRecDepth 8192
set_option maxHeartbeats 550000

namespace RegScript.NanoBase.MountedTrace
open CandidateProbe OperandFrame PresentedExecution ControlBranch

private abbrev cs := RawSpend.cells
private abbrev payload (s : PresentedFrame.Shape) (extra : Nat) := PresentedExecution.ports s cs extra

/-- The payload staging row occupies the reusable arithmetic/hash area,
separate from the persistent transaction cache and curve parameters. -/
private theorem stageBefore (s : PresentedFrame.Shape) (extra : Nat) (l : Layout n (M s extra))
    (off : before l ((PresentedWalk.extension s 64 cs (workspace extra)).inside (Product.left _ extra))) :
    before l (payload s extra).scratch :=
  outside_embedding _ _ _ (outside_embedding _ _ _ (outside_embedding _ _ _ (outside_embedding _ _ _ off)))

private theorem workBefore (s : PresentedFrame.Shape) (extra : Nat) (l : Layout n (M s extra))
    (off : before l (PresentedWalk.extension s 64 cs (workspace extra))) :
    before l (payload s extra).scratch := stageBefore s extra l (outside_embedding _ _ _ off)

private theorem contextBefore (s : PresentedFrame.Shape) (extra : Nat) :
    before (extension s cs extra) (payload s extra).scratch := by
  apply stageBefore
  apply embedding_before
  apply before_symm
  intro i;simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

set_option allowUnsafeReducibility true
attribute [local irreducible] PresentedScan.size StoreFrame.size RawSpend.cells MeteredCall.Size
  PresentedWalk.store PresentedWalk.scanned PresentedWalk.extension
  Layout.load StoreFrame.store

private theorem staged (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (row : Frame Width)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (payload s extra).scratch) :
    holds i refs os ((payload s extra).scratch.put f row) st := by
  let w := workspace extra
  let p := payload s extra
  let g := p.scratch.put f row
  have same {n} (l : Layout n (M s extra)) (off : before l p.scratch) : l.get g=l.get f := by
    funext j;simp only [g,Layout.get,Layout.put,off j]
  have store := same (MountedSeed.store s extra) (workBefore s extra _ (before_symm _ _ (PresentedWalk.extension_store s 64 cs w)))
  have meter := congrArg (fun v => (StoreFrame.counters 64 cs).get v) store
  exact stateEffect s extra i refs os f g st st old (store.symm ▸ old.1.ages) rfl
    (store.symm ▸ old.1.values) old.1.fits (meter.trans old.1.counters)
    old.1.room rfl (same _ (workBefore s extra _ (PresentedWalk.scanned_extension s 64 cs w)))
    ((same _ (contextBefore s extra)).symm ▸ old.1.context)
    (fun j n h => same _ (workBefore s extra _ (PresentedWalk.controlField_extension s 64 cs w j n h)))
    (fun slot h => same slot (borrow slot h))

/-- A row assembled from authenticated byte pins is copied directly to
a register or pushed onto stack zero with the release width/depth checks. -/
theorem payloadWrite (i : Input s extra) (refs os) (f : Frame (M s extra)) (st : ReleaseMachine.State)
    (old : holds i refs os f st) (dst : Fin 16) (src : RowSource (PresentedScan.size s)) (v : Bytes)
    (row : (fun j => (src j).read ((payload s extra).source.get f))=BankProgram.encodeValue 520 v)
    (bounded : v.length≤520)
    (borrow : ∀ slot,i.borrowed=some slot → before slot (MountedSeed.store s extra) ∧ before slot (payload s extra).scratch) :
    Option.Rel (holds i refs os) (eval (WalkPayload.putRow (payload s extra) (by decide) dst src) f)
      ((ReleaseMachine.write dst.val v st).map Prod.snd) := by
  let p := payload s extra
  let w := workspace extra
  let state := MountedSeed.store s extra
  let value := BankProgram.encodeValue 520 v
  have dec : BankProgram.decodeRow 520 value=v := BankProgram.decode_encode 520 v bounded bounded
  have rep0 : StoreHolds (StoreFrame.store 64 cs) (state.get f) st := old.1.values
  have storeBorrow :=  fun slot h => (borrow slot h).1
  change Option.Rel _ (eval (WalkPayload.putRow p (by decide) dst src) f) _
  by_cases reg : dst.val<15
  · let r : Fin 15 := ⟨dst.val,reg⟩
    let target := state.inside ((StoreFrame.store 64 cs).register r)
    let g := target.put f value
    have saved := WalkBank.saveRegister r v st
    rw [if_pos bounded] at saved
    have writer := WalkPayload.put_register p (by decide) dst reg src f
      (outside_embedding (PresentedWalk.store s 64 cs w) ((StoreFrame.store 64 cs).register r) (MountedSeed.scan s extra) (PresentedWalk.scanned_store s 64 cs w))
    rw [row] at writer
    rw [writer,saved,Option.map_some]
    have rep := StoreFrame.after_register 64 cs (state.get f) st rep0 r value
    rw [dec] at rep
    have current : StoreHolds (StoreFrame.store 64 cs) (state.get g) (WalkBank.recorded r v st) := by
      simpa only [g,target,WalkBank.recorded,Layout.inside_put,Layout.get_put] using rep
    have fit := StoreFrame.after_write_fits 64 cs r.val st _ v old.1.fits saved
    apply Option.Rel.some
    change holds i refs os g (WalkBank.recorded r v st)
    apply bankChange i refs os f g st (WalkBank.recorded r v st).registers st.banks ⟨0,by decide⟩ old storeBorrow current fit
    intro j clean
    change target.put f value j=f j
    rw [Layout.put,show target.localPin j=none from clean.1 r]
  · let f' := p.scratch.put f value
    have staged_ := staged i refs os f st old value (fun slot h => (borrow slot h).2)
    have off := before_symm _ _ (workBefore s extra state (before_symm _ _ (PresentedWalk.extension_store s 64 cs w)))
    have rep1 : StoreHolds (StoreFrame.store 64 cs) (state.get f') st := staged_.1.values
    have write := WalkValue.write_source (bs:=64) (cs:=cs) state p.scratch (by decide) dst.val f' st rep1 off
    have read : valueOf p.scratch f'=v := by rw [valueOf,show p.scratch.get f'=value from Layout.get_put ..,dec]
    have result := write (read ▸ bounded)
    rw [read] at result
    have copied := Layout.load_all p.source p.scratch (workBefore s extra p.source (PresentedWalk.scanned_extension s 64 cs w)) src f
    rw [row] at copied
    rw [WalkPayload.putRow,dif_neg reg,eval,Layout.eval_loadPlan,copied,Option.bind_some]
    change Option.Rel _ (eval (WalkValue.write state p.scratch (by decide) dst.val) f') _
    cases saved : ReleaseMachine.write dst.val v st with
    | none => rw [saved] at result;rw [result];exact .none
    | some pair =>
      obtain ⟨⟨⟩,t⟩ := pair
      rw [saved] at result
      obtain ⟨g,ran,recorded,keep⟩ := result
      rw [ran]
      have fit := StoreFrame.after_write_fits 64 cs dst.val st t v old.1.fits saved
      have fields := writeFields dst.val v st t saved
      have next := bankChange i refs os f' g st t.registers t.banks ⟨0,by decide⟩ staged_ storeBorrow (fields ▸ recorded) (fields ▸ fit) keep
      exact .some (fields.symm ▸ next)

end RegScript.NanoBase.MountedTrace
