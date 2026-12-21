import RegScript.Nano.Batch.Wire

namespace RegScript.NanoBase.BatchContext
open ReleaseBatch UlebSelect

/-- The opcode's byte lanes and directory limits can occupy any caller
layout. All three stages use the same frame. Only the schedule writes
scratch, and its result, including every token mark, is live at return. -/
structure Ports (n : Nat) where
  bytes : BytePins n
  banks : Fin 32 → Fin n
  free : Fin 32 → Fin n

private def offset (p : BytePins n) (off : Nat) : BytePins n := fun j => p (off+j)

private theorem slice_enc (p : BytePins n) (bs : Bytes) (f : Frame n) (enc : Encoded p f bs)
    (off len : Nat) : Encoded (offset p off) f ((bs.drop off).take len) := by
  intro i hi b
  simp only [List.getElem_take,List.getElem_drop]
  exact enc _ (by simp at hi; omega) _

private theorem tail_enc (p : BytePins n) (bs : Bytes) (f : Frame n) (enc : Encoded p f bs)
    (off : Nat) : Encoded (offset p off) f (bs.drop off) := by
  intro i hi b
  simp only [List.getElem_drop]
  exact enc _ (by simp at hi; omega) _

/-- The mutable scratch prefix can have a different size for each
physical envelope branch. Its location is fixed before the program runs. -/
abbrev Scratch (n m : Nat) := (a s : Nat) → a≤n → s≤n → Layout (BatchSchedule.width a s) m

def arStart (v : BatchFrame.Fields) := 1+v.sizeWidth
def idStart (a : Nat) (v : BatchFrame.Fields) := arStart v + a + v.countWidth
def payloadStart (a : Nat) (v : BatchFrame.Fields) := idStart a v + v.count

private def after (p : Ports input) (src : Layout input m) (n a : Nat) (v : BatchFrame.Fields)
    (scratch : Scratch n m) (next : (a : Nat) → (v : BatchFrame.Fields) → Layout (BatchSchedule.width a v.size) m → Body m) :
    Body m :=
  if bounds : a≤n ∧ v.size≤n then
    let temp := scratch a v.size bounds.1 bounds.2
    let ar := offset p.bytes (arStart v)
    let ids := offset p.bytes (idStart a v)
    let payload := offset p.bytes (payloadStart a v)
    .seq (src.link (BatchPolicy.checkAt a v.count ar ids p.banks p.free))
      (.seq (src.load temp (BatchSchedule.sources a v.size ar payload (min 255 v.count).toUInt8) (List.finRange _))
        (.seq (temp.link (BatchSchedule.body a v.size)) (next a v temp)))
  else .reject

def body (p : Ports input) (src : Layout input m) (n : Nat) (chooseRoutines : (Nat → Body m) → Body m)
    (scratch : Scratch n m)
    (next : (a : Nat) → (v : BatchFrame.Fields) → Layout (BatchSchedule.width a v.size) m → Body m) : Body m :=
  BatchFrame.parseAt n (fun j i => src.pin (p.bytes j i)) chooseRoutines (fun a v => after p src n a v scratch next)

theorem parts (bs : Bytes) (a : Nat) (v : BatchFrame.Fields) (h : BatchFrame.plan a bs = some v) :
    a≤bs.length ∧ v.size≤bs.length ∧
    ((bs.drop (arStart v)).take a).length = a ∧
    ((bs.drop (idStart a v)).take v.count).length = v.count ∧
    ((bs.drop (payloadStart a v)).take v.size).length = v.size := by
  simp only [BatchFrame.plan,bind,guard,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨_,_,s,w,_,_,_,_,_,c,k,_,_,ok,e⟩ := h
  have bound : 1+w+a+k+c+s≤bs.length := by split at ok <;> simp_all
  cases e
  simp [arStart,idStart,payloadStart]
  omega

theorem spans (a : Nat) (v : BatchFrame.Fields) (bs : Bytes) :
    BatchFrame.unpack a bs v =
      (⟨(bs.headD 0).toNat+1,(bs.drop (arStart v)).take a,
        (bs.drop (idStart a v)).take v.count,(bs.drop (payloadStart a v)).take v.size⟩,
        bs.drop (payloadStart a v+v.size)) := by
  simp [BatchFrame.unpack,arStart,idStart,payloadStart,List.drop_drop,Nat.add_assoc]

def resize {a b s t : Nat} (ar : a=b) (sz : s=t) (f : Frame (BatchSchedule.width a s)) :
    Frame (BatchSchedule.width b t) := (show BatchSchedule.width a s = BatchSchedule.width b t by rw [ar,sz]) ▸ f

private theorem handoff (src : Layout i m) (ar pay : BytePins i) (as bs : Bytes) (f : Frame m)
    (a size : Nat) (arLen : as.length=a) (plLen : bs.length=size) (count : UInt8)
    (temp : Layout (BatchSchedule.width a size) m)
    (apart : ∀ j, temp.localPin (src.pin j) = none)
    (arOK : Encoded ar (src.get f) as) (plOK : Encoded pay (src.get f) bs) (next : Body m) :
    run (.seq (src.load temp (BatchSchedule.sources a size ar pay count) (List.finRange _))
      (.seq (temp.link (BatchSchedule.body a size)) next)) f =
      (run (BatchSchedule.body as.length bs.length) (BatchSchedule.inputFrame as bs count)).bind
        (fun out => run next (temp.put f (resize arLen plLen out))) := by
  subst a; subst size
  rw [run,Layout.load_all src temp apart,BatchSchedule.sources_eq _ _ _ _ _ _ arOK plOK,Option.bind_some,run,
    ← Layout.link_put]
  cases run (BatchSchedule.body as.length bs.length) (BatchSchedule.inputFrame as bs count) <;> rfl

/-- A continuation may inspect the branch-selected scratch directly.
The theorem relates its outcome to the physically produced record list
and the untouched tail in the release parser for all possible inputs. -/
theorem body_refines (p : Ports input) (src : Layout input m) (f : Frame m) (bs : Bytes) (a : Nat)
    (banks free : Fin (2^32)) (chooseRoutines : (Nat → Body m) → Body m) (scratch : Scratch bs.length m)
    (next : (a : Nat) → (v : BatchFrame.Fields) → Layout (BatchSchedule.width a v.size) m → Body m)
    (observe : Frame m → Option α) (post : Batch × Bytes → Option α)
    (wire : Encoded p.bytes (src.get f) bs)
    (bankBits : ∀ i, src.get f (p.banks i)=banks.val.testBit i.val)
    (freeBits : ∀ i, src.get f (p.free i)=free.val.testBit i.val)
    (select : ∀ g, run (chooseRoutines g) f = if a≤bs.length then run (g a) f else none)
    (apart : ∀ a s ha hs i, (scratch a s ha hs).localPin (src.pin i) = none)
    (resume : ∀ v (_chosen : BatchFrame.plan a bs=some v) (ha : a≤bs.length) (hs : v.size≤bs.length),
      let r := (BatchFrame.unpack a bs v).1
      let temp := scratch a v.size ha hs
      let arities := (bs.drop (arStart v)).take a
      let payload := (bs.drop (payloadStart a v)).take v.size
      ∀ (arLen : arities.length=a) (plLen : payload.length=v.size)
        (out : Frame (BatchSchedule.width arities.length payload.length)),
        (run (next a v temp) (temp.put f (resize arLen plLen out))).bind observe =
          post (⟨r.visits,r.banks,r.arities,BatchSchedule.output arities.length payload out⟩,(BatchFrame.unpack a bs v).2)) :
    (run (body p src bs.length chooseRoutines scratch next) f).bind observe =
      (ReleaseBatch.read a banks free bs).bind post := by
  rw [body,BatchFrame.parseAt_eq a bs _ _ f (fun off => tail_enc _ _ f (fun i hi b => wire i hi b) off) select]
  rw [← BatchWire.read_eq,BatchWire.read]
  have frameRead : BatchFrame.read a bs = (BatchFrame.plan a bs).map (BatchFrame.unpack a bs) := by
    rw [BatchFrame.read_eq,BatchFrame.source]
  rw [frameRead]
  cases planned : BatchFrame.plan a bs with
  | none => rfl
  | some v =>
    obtain ⟨ha,hs,arLen,idLen,plLen⟩ := parts bs a v planned
    let arities := (bs.drop (arStart v)).take a
    let ids := (bs.drop (idStart a v)).take v.count
    let payload := (bs.drop (payloadStart a v)).take v.size
    let temp := scratch a v.size ha hs
    let count := (min 255 v.count).toUInt8
    have ar : Encoded (offset p.bytes (arStart v)) (src.get f) arities := slice_enc _ _ _ wire _ _
    have idE : Encoded (offset p.bytes (idStart a v)) (src.get f) ids := slice_enc _ _ _ wire _ _
    have pl : Encoded (offset p.bytes (payloadStart a v)) (src.get f) payload := slice_enc _ _ _ wire _ _
    have policy := BatchPolicy.checkAt_eq arities ids _ _ _ _ banks free (src.get f) ar idE bankBits freeBits
    have check : run (BatchPolicy.checkAt a v.count (offset p.bytes (arStart v)) (offset p.bytes (idStart a v)) p.banks p.free) (src.get f) =
        if BatchPolicy.check arities ids banks free then some (src.get f) else none := by
      have arEq : arities.length=a := arLen
      have idEq : ids.length=v.count := idLen
      rw [arEq,idEq] at policy
      rw [policy,BatchPolicy.check_eq]; rfl
    have raw := spans a v bs
    simp only [Option.bind_some,Option.map_some,bind,pure] 
    rw [after,dif_pos ⟨ha,hs⟩,run,Layout.link_eq,check]
    rw [raw]
    change _ = (((guard (BatchPolicy.check arities ids banks free = true) : Option Unit).bind fun _ =>
        (BatchSchedule.read arities payload (min 255 ids.length).toUInt8).bind fun calls =>
          some (Batch.mk ((bs.headD 0).toNat+1) ids arities calls,bs.drop (payloadStart a v+v.size)))).bind post
    by_cases valid : BatchPolicy.check arities ids banks free
    · simp only [valid,guard,if_true,pure,Option.map_some,Option.bind_some,Layout.put_get]
      rw [handoff src _ _ arities payload f a v.size arLen plLen count _ (apart _ _ ha hs) ar pl]
      have ni : ids.length = v.count := idLen
      rw [ni]
      unfold BatchSchedule.read
      change _ = (((run (BatchSchedule.body arities.length payload.length) (BatchSchedule.inputFrame arities payload count)).map
        (BatchSchedule.output arities.length payload)).bind fun calls => some
          (Batch.mk ((bs.headD 0).toNat+1) ids arities calls,bs.drop (payloadStart a v+v.size))).bind post
      cases got : run (BatchSchedule.body arities.length payload.length) (BatchSchedule.inputFrame arities payload count) with
      | none => rfl
      | some g =>
        simp only [Option.map_some,Option.bind_some]
        simpa only [raw] using resume v planned ha hs arLen plLen g
    · simp [valid,guard,failure]

end RegScript.NanoBase.BatchContext
