import RegScript.Nano.Batch.Context

namespace RegScript.NanoBase.BatchRecord
open ReleaseBatch Compile BatchContext

abbrev raw (n : Nat) := (n+1)*8 + ((n+1)+(32+32))
private abbrev capacity (n : Nat) := BatchSchedule.width n n
private abbrev receipt (n : Nat) := 5*(n+1)
abbrev width (n : Nat) := raw n+capacity n+receipt n

private def src (n : Nat) : Layout (raw n) (width n) := .slice 0 (by unfold width; omega)
private def dst (n : Nat) : Layout (receipt n) (width n) := .slice (raw n+capacity n) (by unfold width; omega)

private theorem fits (a s n : Nat) (ha : a≤n) (hs : s≤n) : BatchSchedule.width a s ≤ capacity n := by
  change ((a+1)*8+(s+1)*8+8)+((s+1+8)+s*8) ≤ ((n+1)*8+(n+1)*8+8)+((n+1+8)+n*8)
  omega

private def temp (n : Nat) : Scratch n (width n) := fun a s ha hs =>
  Layout.slice (raw n) (by have := fits a s n ha hs; unfold width; omega)

private def counters (n : Nat) := Product.right ((n+1)*8) ((n+1)+(32+32))
def oneHot (n : Nat) (i : Fin (n+1)) := (counters n).pin ((Product.left (n+1) (32+32)).pin i)
private def bounds (n : Nat) (i : Fin (32+32)) := (counters n).pin ((Product.right (n+1) (32+32)).pin i)

def ports (n : Nat) : Ports (raw n) where
  bytes j i := (Product.left ((n+1)*8) _).pin (wire ⟨min j n,by omega⟩ i)
  banks i := bounds n ((Product.left 32 32).pin i)
  free i := bounds n ((Product.right 32 32).pin i)

def data (a : Nat) (b f : Fin (2^32)) (bs : Bytes) : Frame (raw bs.length) :=
  Product.pack (pack fun r i => (bs[r.val]?.getD 0).toBitVec.getLsbD i.val)
    (Product.pack (fun r => decide (r.val=a)) (Product.pack (fun i => b.val.testBit i.val) (fun i => f.val.testBit i.val)))

def inputFrame (routines : Nat) (banks free : Fin (2^32)) (bs : Bytes) : Frame (width bs.length) :=
  (src bs.length).put (fun _ => false) (data routines banks free bs)

private def choose (n : Nat) (next : Nat → Body (width n)) : List (Fin (n+1)) → Body (width n)
  | [] => .reject
  | i::is => .branch ((src n).pin (oneHot n i)) (next i.val) (choose n next is)

private theorem choose_eq (bs : Bytes) (a : Nat) (b f : Fin (2^32)) (next : Nat → Body (width bs.length))
    (xs : List (Fin (bs.length+1))) :
    run (choose bs.length next xs) (inputFrame a b f bs) =
      if a∈xs.map Fin.val then run (next a) (inputFrame a b f bs) else none := by
  have pin (i : Fin (bs.length+1)) : inputFrame a b f bs ((src _).pin (oneHot _ i)) = decide (i.val=a) := by
    change (src _).get ((src _).put _ _) _ = _
    simp [oneHot,counters,data]
  induction xs with
  | nil => simp [choose,run]
  | cons x xs ih =>
    by_cases eqn : x.val=a
    · simp [choose,run,pin,eqn]
    · simp [choose,run,pin,eqn,Ne.symm eqn,ih]

private def numbers (a : Nat) (v : BatchFrame.Fields) : Fin 5 → Nat
  | 0 => a | 1 => v.size | 2 => v.sizeWidth | 3 => v.count | _ => v.countWidth

private def encode (n a : Nat) (v : BatchFrame.Fields) : Frame (receipt n) :=
  pack fun r i => decide (numbers a v r = i.val)

private def decode (n : Nat) (f : Frame (receipt n)) : Nat × BatchFrame.Fields :=
  let read (r : Fin 5) := (((List.finRange (n+1)).find? (view f r)).map Fin.val).getD 0
  (read 0,⟨read 1,read 2,read 3,read 4⟩)

private theorem decode_eq (n a : Nat) (v : BatchFrame.Fields) (ha : a≤n) (hs : v.size≤n)
    (hw : v.sizeWidth≤n) (hc : v.count≤n) (hk : v.countWidth≤n) : decode n (encode n a v) = (a,v) := by
  have found (r : Fin 5) (le : numbers a v r≤n) :
      (((List.finRange (n+1)).find? (fun i => decide (numbers a v r=i.val))).map Fin.val).getD 0 = numbers a v r := by
    cases q : (List.finRange (n+1)).find? (fun i => decide (numbers a v r=i.val)) with
    | none => exact False.elim ((List.find?_eq_none.mp q ⟨numbers a v r,by omega⟩ (List.mem_finRange _)) (by simp))
    | some x => simpa [eq_comm] using List.find?_some q
  simp only [decode,encode,view_pack]
  rw [found 0 ha,found 1 hs,found 2 hw,found 3 hc,found 4 hk]
  rfl

private def store (n a : Nat) (v : BatchFrame.Fields) := (dst n).link (Product.constant (encode n a v))

/-- The producer writes a five-field receipt and keeps the bytes, tag
marks and partial-argument state of its selected schedule at fixed
scratch offsets. The input data never participates in compilation. -/
def body (n : Nat) := BatchContext.body (ports n) (src n) n (fun g => choose n g (List.finRange _))
  (temp n) (fun a v _ => store n a v)

private def render (n a : Nat) (v : BatchFrame.Fields) (decoded : Raw × Bytes) (f : Frame (width n)) : Option (Batch × Bytes) :=
  let r := decoded.1
  if h : a≤n ∧ v.size≤n ∧ r.arities.length=a ∧ r.payload.length=v.size then
    let marks := (temp n a v.size h.1 h.2.1).get f
    let out := resize h.2.2.1.symm h.2.2.2.symm marks
    some (⟨r.visits,r.banks,r.arities,BatchSchedule.output r.arities.length r.payload out⟩,decoded.2)
  else none

private def interpret (bs : Bytes) (f : Frame (width bs.length)) (r : Nat × BatchFrame.Fields) :=
  render bs.length r.1 r.2 (BatchFrame.unpack r.1 bs r.2) f

def observe (bs : Bytes) (f : Frame (width bs.length)) :=
  interpret bs f (decode bs.length ((dst bs.length).get f))

private theorem resize_back {a b s t : Nat} (ar : a=b) (sz : s=t) (f : Frame (BatchSchedule.width a s)) :
    resize ar.symm sz.symm (resize ar sz f) = f := by cases ar; cases sz; rfl

def read (a : Nat) (b f : Fin (2^32)) (bs : Bytes) :=
  (run (body bs.length) (inputFrame a b f bs)).bind (observe bs)

private theorem keep (n a s : Nat) (ha : a≤n) (hs : s≤n) (f : Frame (width n)) (out : Frame (receipt n)) :
    (temp n a s ha hs).get ((dst n).put f out) = (temp n a s ha hs).get f := by
  funext i
  have h : ¬ raw n+capacity n ≤raw n+i.val := by have := fits a s n ha hs; have := i.isLt; omega
  simp [Layout.get,Layout.put,temp,dst,Layout.slice,h]

theorem read_eq (a : Nat) (b f : Fin (2^32)) (bs : Bytes) : read a b f bs = ReleaseBatch.read a b f bs := by
  have wire : UlebSelect.Encoded (ports bs.length).bytes (data a b f bs) bs := by
    intro j hj i
    simp only [ports,data,Product.pack_left]
    change view (pack _) _ _ = _
    rw [view_pack]
    simp [Nat.min_eq_left (Nat.le_of_lt hj),List.getElem?_eq_getElem hj]
  have bank (i : Fin 32) : data a b f bs ((ports bs.length).banks i)=b.val.testBit i.val := by
    simp [ports,data,bounds,counters]
  have free (i : Fin 32) : data a b f bs ((ports bs.length).free i)=f.val.testBit i.val := by
    simp [ports,data,bounds,counters]
  have count (g) : run (choose bs.length g (List.finRange _)) (inputFrame a b f bs) =
      if a≤bs.length then run (g a) (inputFrame a b f bs) else none := by
    rw [choose_eq]
    have h : a ∈ (List.finRange (bs.length+1)).map Fin.val ↔ a≤bs.length := by simp [List.mem_map,Fin.exists_iff]; omega
    simp only [h]
  have apart (a s : Nat) (ha : a≤bs.length) (hs : s≤bs.length) (j : Fin (raw bs.length)) :
      (temp bs.length a s ha hs).localPin ((src bs.length).pin j) = none := by
    simp [temp,src,Layout.slice,Nat.not_le_of_gt j.isLt]
  unfold read body
  rw [BatchContext.body_refines _ _ _ _ a b f _ _ _ (observe bs) some
    (by simpa [inputFrame] using wire) (by simpa [inputFrame] using bank) (by simpa [inputFrame] using free) count apart]
  · simp
  · intro v planned ha hs
    dsimp only
    intro arLen plLen out
    obtain ⟨_,hw,hc,hk⟩ := BatchFrame.fits a bs v planned
    have outModel := spans a v bs
    simp only [store,Layout.link_eq,Product.constant_eq,Option.map_some,Option.bind_some,observe,Layout.get_put,
      decode_eq bs.length a v ha hs hw hc hk,interpret,outModel]
    unfold render
    dsimp only
    rw [dif_pos ⟨ha,hs,arLen,plLen⟩,keep,Layout.get_put,resize_back]


private theorem countBound {a : Nat} {bs : Bytes} {v : BatchFrame.Fields}
    (h : BatchFrame.plan a bs=some v) : v.count≤255 := by
  simp only [BatchFrame.plan,bind,guard,Option.bind_eq_some_iff,Prod.exists] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,c,k,decoded,_,_,eqVal⟩ := h
  cases eqVal
  simp only [UlebSelect.bounded,bind,guard,Option.bind_eq_some_iff,Prod.exists] at decoded
  obtain ⟨x,rest,_,_,admitted,eqn⟩ := decoded
  have cap : x≤min bs.length 255 := by split at admitted <;> simp_all
  simp only [pure,Option.some.injEq,Prod.mk.injEq] at eqn
  dsimp
  omega

def clampWord (v cap : Nat) (bound : cap<2^32) : Fin (2^32) := ⟨min v cap,by omega⟩

/-- No BATCH can inspect a bank index above 255 or reserve more than
4*255 cursor bytes. These saturations also cover unbounded model inputs. -/
def scan (a banks free : Nat) (bs : Bytes) :=
  read a (clampWord banks 256 (by decide)) (clampWord free 1020 (by decide)) bs

theorem scan_eq (a banks free : Nat) (bs : Bytes) : scan a banks free bs = ReleaseBatch.read a banks free bs := by
  rw [scan,read_eq]
  simp only [ReleaseBatch.read,← BatchFrame.source,clampWord]
  cases h : BatchFrame.plan a bs with
  | none => rfl
  | some v =>
    obtain ⟨_,_,_,idLen,_⟩ := parts bs a v h
    have room := countBound h
    have ids (b : UInt8) : decide (b.toNat<min banks 256) = decide (b.toNat<banks) := by
      have := b.toNat_lt
      simp [Nat.lt_min,show b.toNat<256 from this]
    have limit : 4*v.count≤min free 1020 ↔ 4*v.count≤free := by omega
    simp only [Option.map_some,bind,Option.bind_some,spans,Raw.decode,idLen,limit,ids]

theorem limits_eq (a banks free : Nat) (bs : Bytes) :
    ReleaseBatch.read a (clampWord banks 256 (by decide)) (clampWord free 1020 (by decide)) bs =
      ReleaseBatch.read a banks free bs := by
  rw [← read_eq]; exact scan_eq a banks free bs

theorem data_bytes (a : Nat) (b f : Fin (2^32)) (bs : Bytes) :
    UlebSelect.Encoded (ports bs.length).bytes (data a b f bs) bs := by
  intro j hj i
  simp only [ports,data,Product.pack_left]
  change view (pack _) _ _ = _
  rw [view_pack]
  simp [Nat.min_eq_left (Nat.le_of_lt hj),List.getElem?_eq_getElem hj]

theorem data_bounds (a : Nat) (b f : Fin (2^32)) (bs : Bytes) (i : Fin 32) :
    data a b f bs ((ports bs.length).banks i)=b.val.testBit i.val ∧
    data a b f bs ((ports bs.length).free i)=f.val.testBit i.val := by
  simp [ports,data,bounds,counters]

theorem data_count (a : Nat) (b f : Fin (2^32)) (bs : Bytes) (i : Fin (bs.length+1)) :
    data a b f bs (oneHot bs.length i) = decide (i.val=a) := by simp [data,oneHot,counters]

private def packed := BatchWire.read

@[csimp] private theorem scan_packed : scan = packed := by
  funext a b f bs
  rw [scan_eq,packed,BatchWire.read_eq]

#guard (scan 2 1 4 [0,9,2,0,1,0,0,0,2,42,43,1,128,1,1,99]).map (fun (b,t) =>
  (b.records,t)) == some ([⟨0,[.literal [42,43],.fromBank 0 128]⟩,⟨1,[]⟩],[99])
#guard (scan 1 1 4 [0,3,1,1,0,0,1,128]).isNone

end RegScript.NanoBase.BatchRecord
