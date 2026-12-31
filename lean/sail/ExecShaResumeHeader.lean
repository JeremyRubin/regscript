import ExecShaResumeFields

/-! Read all forty bytes, including three temporary spills. The saved state is outside the stack even when it aliases the output buffer. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Sha.Resume

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

open Extensions.StreamingSha

variable {domain : Nat → Prop} {text : List Nat} {v w t u : Registers}
  {m a z : RAM} {s : Cpu} {start update fuel sp ctx pc p i : Nat}
  {st : Extensions.StreamingSha.State} {saved xs ys : Bytes} {parts : List Bytes}
  {finish framed : Bool}

structure Header (domain : Nat → Prop) (v : Registers) (sp : Nat) (m : RAM) (xs : Bytes) : Prop where
  size : 40 ≤ xs.length
  source : SourceOp.Borrow domain m (v 10) xs
  away : v 10+xs.length ≤ sp ∨ sp+288 ≤ v 10

theorem Header.addr (header : Header domain v sp m xs) {n : Nat} (offset : n < 40) :
    rv.plus (v 10) n = v 10+n := by
  have := header.size
  have := header.source.room
  exact Nat.mod_eq_of_lt (by omega)

theorem Header.get (header : Header domain v sp m xs) (n : Nat) (offset : n < 40) :
    readLE m 1 (v 10+n) = atByte xs n := by
  have := header.size
  apply header.source.bytes
  rw [octet,List.getElem?_eq_getElem (by omega)]
  rfl

theorem Header.mapped (header : Header domain v sp m xs) (n : Nat) (offset : n < 40) :
    Mapped domain 1 (v 10+n) := by
  have := header.size
  exact fun j lo hi => header.source.mapped j (by omega) (by omega)

theorem Header.keep (header : Header domain v sp m xs)
    (same : ∀ j, j < sp+48 ∨ sp+72 ≤ j → a j = m j) : Header domain v sp a xs := by
  have := header.away
  exact ⟨header.size,header.source.keep (fun j lo hi => same j (by omega)),header.away⟩

def spill1 (sp : Nat) (m : RAM) (xs : Bytes) := storeLE m 8 (sp+48) (atByte xs 2)

def spill2 (sp : Nat) (m : RAM) (xs : Bytes) := storeLE (spill1 sp m xs) 8 (sp+64) (atByte xs 3)

def spills (sp : Nat) (m : RAM) (xs : Bytes) := storeLE (spill2 sp m xs) 8 (sp+56) (atByte xs 7)

theorem spills.keep (sp : Nat) (m : RAM) (xs : Bytes) {j : Nat} (away : j < sp+48 ∨ sp+72 ≤ j) :
    spills sp m xs j = m j := by
  unfold spills spill2 spill1
  iterate 3 refine (store_outside _ _ _ _ _ (by omega)).trans ?_
  rfl

theorem spills.get (sp : Nat) (m : RAM) (xs : Bytes) :
    readLE (spills sp m xs) 8 (sp+48) = atByte xs 2 ∧
    readLE (spills sp m xs) 8 (sp+64) = atByte xs 3 ∧
    readLE (spills sp m xs) 8 (sp+56) = atByte xs 7 := by
  unfold spills spill2 spill1
  refine ⟨?_,?_,?_⟩
  · iterate 2 refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by have := atByte_lt xs 2; omega)
  · refine (Verifier.read_disjoint _ _ _ _ _ _ (by omega)).trans ?_
    exact read_store _ _ _ _ (by have := atByte_lt xs 3; omega)
  · exact read_store _ _ _ _ (by have := atByte_lt xs 7; omega)

theorem Code.stateLowRun (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (ready : Ready s w (ptr (start+28))) (cover : Covers s m domain)
    (live : Reading domain v w pc sp m)
    (src : Header domain v sp m xs) :
    Link.AtPC text domain s 19 (start+47)
      (stateLowAt w xs) (spills sp m xs) := by
  have h1 : Header domain v sp (spill1 sp m xs) xs :=
    src.keep (fun j h => store_outside _ _ _ _ _ (by omega))
  have h2 : Header domain v sp (spill2 sp m xs) xs :=
    h1.keep (fun j h => store_outside _ _ _ _ _ (by omega))
  have h3 : Header domain v sp (spills sp m xs) xs := src.keep (fun _ h => spills.keep _ _ _ h)
  apply image.segment (by decide) ready cover
  rw [code.stateLow,live.source,live.ptr]
  simp (disch := decide) only [src.addr,live.stack.addr]
  refine Link.Reaches.load (src.mapped 0 (by decide)) (src.get 0 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 1 (by decide)) (src.get 1 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 2 (by decide)) (src.get 2 (by decide)) ?_
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (h1.mapped 3 (by decide)) (h1.get 3 (by decide)) ?_
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (h2.mapped 4 (by decide)) (h2.get 4 (by decide)) ?_
  refine Link.Reaches.load (h2.mapped 5 (by decide)) (h2.get 5 (by decide)) ?_
  refine Link.Reaches.load (h2.mapped 6 (by decide)) (h2.get 6 (by decide)) ?_
  refine Link.Reaches.load (h2.mapped 7 (by decide)) (h2.get 7 (by decide)) ?_
  refine Link.Reaches.store rfl ?_
  refine Link.Reaches.load (h3.mapped 8 (by decide)) (h3.get 8 (by decide)) ?_
  refine Link.Reaches.load (h3.mapped 9 (by decide)) (h3.get 9 (by decide)) ?_
  refine Link.Reaches.load (h3.mapped 10 (by decide)) (h3.get 10 (by decide)) ?_
  refine Link.Reaches.load (h3.mapped 11 (by decide)) (h3.get 11 (by decide)) ?_
  refine Link.Reaches.load (h3.mapped 12 (by decide)) (h3.get 12 (by decide)) ?_
  refine Link.Reaches.load (h3.mapped 13 (by decide)) (h3.get 13 (by decide)) ?_
  refine Link.Reaches.load (h3.mapped 14 (by decide)) (h3.get 14 (by decide)) ?_
  refine Link.Reaches.load (h3.mapped 15 (by decide)) (h3.get 15 (by decide)) ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.stateHighRun (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+47) w m)
    (live : Reading domain v w pc sp m)
    (src : Header domain v sp m xs) :
    Link.AtPC text domain s (fuel+20) (start+67)
      (stateHighAt rv w xs) m := by
  apply hit.then_segment image (by decide)
  rw [code.stateHigh,live.source]
  simp (disch := decide) only [src.addr]
  refine Link.Reaches.load (src.mapped 33 (by decide)) (src.get 33 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 34 (by decide)) (src.get 34 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 35 (by decide)) (src.get 35 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 16 (by decide)) (src.get 16 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 17 (by decide)) (src.get 17 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 18 (by decide)) (src.get 18 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 19 (by decide)) (src.get 19 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 20 (by decide)) (src.get 20 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 21 (by decide)) (src.get 21 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 22 (by decide)) (src.get 22 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 23 (by decide)) (src.get 23 (by decide)) ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.countLowRun (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+67) w m)
    (live : Reading domain v w pc sp m)
    (src : Header domain v sp m xs) :
    Link.AtPC text domain s (fuel+16) (start+83)
      (countLowAt rv w xs) m := by
  apply hit.then_segment image (by decide)
  rw [code.countLow,live.source]
  simp (disch := decide) only [src.addr]
  refine Link.Reaches.load (src.mapped 36 (by decide)) (src.get 36 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 37 (by decide)) (src.get 37 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 38 (by decide)) (src.get 38 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 39 (by decide)) (src.get 39 (by decide)) ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.countHighRun (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+83) w m)
    (live : Reading domain v w pc sp m)
    (src : Header domain v sp m xs) :
    Link.AtPC text domain s (fuel+20) (start+103)
      (countHighAt rv w xs) m := by
  apply hit.then_segment image (by decide)
  rw [code.countHigh,live.source]
  simp (disch := decide) only [src.addr]
  refine Link.Reaches.load (src.mapped 24 (by decide)) (src.get 24 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 25 (by decide)) (src.get 25 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 26 (by decide)) (src.get 26 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 27 (by decide)) (src.get 27 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 28 (by decide)) (src.get 28 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 29 (by decide)) (src.get 29 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 30 (by decide)) (src.get 30 (by decide)) ?_
  refine Link.Reaches.load (src.mapped 31 (by decide)) (src.get 31 (by decide)) ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.assembleRun (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+103) w (spills sp m xs))
    (live : Reading domain v w pc sp (spills sp m xs))
    (src : Header domain v sp (spills sp m xs) xs) :
    Link.AtPC text domain s (fuel+15) (start+118)
      (assembleAt rv w xs) (spills sp m xs) := by
  obtain ⟨low,mid,high⟩ := spills.get sp m xs
  apply hit.then_segment image (by decide)
  rw [code.assemble,live.source,live.ptr]
  simp (disch := decide) only [src.addr,live.stack.addr]
  refine Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega)) low ?_
  refine Link.Reaches.load (src.mapped 32 (by decide)) (src.get 32 (by decide)) ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.joinRun (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+118) w (spills sp m xs))
    (live : Reading domain v w pc sp (spills sp m xs)) :
    Link.AtPC text domain s (fuel+17) (start+135)
      (joinAt rv w xs) (spills sp m xs) := by
  obtain ⟨low,mid,high⟩ := spills.get sp m xs
  apply hit.then_segment image (by decide)
  rw [code.join,live.ptr]
  simp (disch := decide) only [live.stack.addr]
  refine Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega)) mid ?_
  refine Link.Reaches.load (fun j lo hi => live.stack.here j (by omega) (by omega)) high ?_
  exact Link.Reaches.tail _ _ _ _

theorem Code.header (code : Code (loadLinked text 0) start update) (image : Link.Image text)
    (ready : Ready s w (ptr (start+28))) (cover : Covers s m domain)
    (live : Reading domain v w pc sp m) (src : Header domain v sp m xs) :
    Reading domain v (assembled rv w xs) pc sp (spills sp m xs) ∧
    Link.AtPC text domain s 107 (start+135) (assembled rv w xs) (spills sp m xs) := by
  have h := src.keep (a := spills sp m xs) (fun _ away => spills.keep _ _ _ away)
  have low := code.stateLowRun image ready cover live src
  have first := (live.stateLow xs).keep (a := spills sp m xs)
    (fun j lo hi => spills.keep _ _ _ (by omega))
  have high := code.stateHighRun image low first h
  have second := first.stateHigh rv xs
  have mid := code.countLowRun image high second h
  have third := second.countLow rv xs
  have last := code.countHighRun image mid third h
  have fourth := third.countHigh rv xs
  have assembled := code.assembleRun image last fourth h
  have fifth := fourth.assemble rv xs
  exact ⟨fifth.join rv xs,code.joinRun image assembled fifth⟩

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Sha.Resume
