import RegScript.Nano.Control.RecordTape
import RegScript.Nano.Scan.Space

namespace RegScript.NanoBase.ScanInput
open ReleaseControl ProgramTokens CandidateProbe

private def gather (src : Layout m k) (dst : Layout a k) (v : Fin a → Signal m) : List (Fin a) → Body k
  | [] => .skip
  | i::is => (writeBit (dst.pin i) (relabel src (v i))).seq (gather src dst v is)

private theorem gather_eq (src : Layout m k) (dst : Layout a k) (v : Fin a → Signal m)
    (separate : ∀ i, dst.localPin (src.pin i)=none) (f : Frame k) (is : List (Fin a)) (s : Frame a) :
    run (gather src dst v is) (dst.put f s) =
      some (dst.put f fun i => if i ∈ is then (v i).read (src.get f) else s i) := by
  have keep (z : Frame a) : src.get (dst.put f z)=src.get f := by funext i; simp [Layout.get,Layout.put,separate]
  induction is generalizing s with
  | nil => simp [gather,run]
  | cons i is ih =>
    simp only [gather,run,writeBit_eq,relabel_eq,keep,Option.bind_some,dst.write,ih]
    congr 2
    funext j
    by_cases same : j=i <;> by_cases member : j ∈ is <;> simp [same,member]

private def pair (a : Fin n → α) (b : Fin m → α) (i : Fin (n+m)) :=
  if h : i.val<n then a ⟨i.val,h⟩ else b ⟨i.val-n,by have := i.isLt; omega⟩

private def octets (a : Fin r → Fin 8 → α) (j : Fin (r*8)) :=
  a ⟨j.val/8,by have := j.isLt; omega⟩ ⟨j.val%8,by omega⟩

private theorem pair_read (a : Fin n → Signal k) (b : Fin m → Signal k) (f : Frame k) :
    (fun i => (pair a b i).read f)=Product.pack (fun i => (a i).read f) (fun j => (b j).read f) := by
  funext i; unfold pair Product.pack; split <;> rfl

private theorem octets_read (a : Fin n → Fin 8 → Signal k) (f : Frame k) :
    (fun i => (octets a i).read f)=Compile.pack (fun r j => (a r j).read f) := rfl

private def words (a : Fin r → Fin 32 → α) (j : Fin (r*32)) :=
  a ⟨j.val/32,by have := j.isLt; omega⟩ ⟨j.val%32,by omega⟩

private theorem words_read (a : Fin n → Fin 32 → Signal k) (f : Frame k) :
    (fun i => (words a i).read f)=Compile.pack (fun r j => (a r j).read f) := rfl

private def lanes (p : Pins n m) (base : DirectoryBindings.Word m) : Fin (RecordPorts.inputs n) → Signal m :=
  pair (octets fun r i => if h : r.val<n then .pin (p.program ⟨r.val,h⟩ i) else .literal false) <|
  pair (fun i => .pin (p.banks i)) <|
  pair (words fun r i => .active p.banks ⟨r.val,by omega⟩ (p.cursors r i)) <|
  pair (fun i => .pin (p.routines i)) <|
  pair (words fun r i => .active p.routines r (p.arities r i)) <|
  pair (fun r => .marker p.routines r p.mode base (p.starts r)) (fun _ => .pin p.mode)

private theorem pack_eq {a b : Frame n} {c d : Frame m} (left : a=b) (right : c=d) :
    Product.pack a c=Product.pack b d := by rw [left,right]

theorem lanes_eq {bs : Bytes} (p : Pins bs.length m) (d : Directory) (mode : Option Nat)
    (base : DirectoryBindings.Word m) (f : Frame m)
    (bytes : ∀ i j, f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : f p.mode=mode.isSome) (live : Live p f d)
    (position : ∀ a, mode=some a → a=(PinnedWord.value base f).toNat) :
    (fun i => (lanes p base i).read f) = RecordPorts.data d mode bs := by
  simp only [lanes,pair_read,octets_read,words_read,RecordPorts.data,BatchRecord.data,BatchWire.data]
  apply pack_eq
  · apply congrArg Compile.pack
    funext i j
    by_cases h : i.val<bs.length
    · simp [h,Signal.read,bytes]
    · simp [h,Signal.read]
  apply pack_eq
  · funext i; rw [Signal.read,bit_eq p.banks f i,live.banks]
  apply pack_eq
  · apply congrArg Compile.pack
    funext i j
    by_cases h : i.val<d.banks.length
    · have stored := live.cursors i _ (List.getElem?_eq_getElem h)
      simp only [Signal.read,live.banks,h,if_true,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]
      exact (bit_eq (p.cursors i) f j).trans (by rw [stored])
    · simp [Signal.read,live.banks,h]
  apply pack_eq
  · funext i; rw [Signal.read,bit_eq p.routines f i,live.routines]
  apply pack_eq
  · apply congrArg Compile.pack
    funext i j
    by_cases h : i.val<d.arities.length
    · have stored := live.arities i _ (List.getElem?_eq_getElem h)
      simp only [Signal.read,live.routines,←live.valid.arities,h,if_true,List.getElem?_eq_getElem h,Option.getD_some]
      exact (bit_eq (p.arities i) f j).trans (by rw [stored])
    · simp [Signal.read,live.routines,←live.valid.arities,h]
  apply pack_eq
  · funext i
    cases mode with
    | none => simp [Signal.read,modeEq,callMarker]
    | some a =>
      by_cases h : i.val<d.starts.2.length
      · have stored := live.starts i _ (List.getElem?_eq_getElem h)
        simp [Signal.read,modeEq,callMarker,live.routines,←live.valid.starts,h,
          position _ rfl,stored]
      · simp [Signal.read,callMarker,live.routines,←live.valid.starts,h]
  · funext i; exact modeEq

def body (p : Pins n m) (base : DirectoryBindings.Word m) (src : Layout m k) (out : Layout (RecordPorts.inputs n) k) :=
  gather src out (lanes p base) (List.finRange _)

theorem body_eq {bs : Bytes} (p : Pins bs.length m) (base : DirectoryBindings.Word m)
    (src : Layout m k) (out : Layout (RecordPorts.inputs bs.length) k)
    (d : Directory) (mode : Option Nat) (f : Frame k) (apart : ∀ i, out.localPin (src.pin i)=none)
    (bytes : ∀ i j, src.get f (p.program i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : src.get f p.mode=mode.isSome) (live : Live p (src.get f) d)
    (position : ∀ a, mode=some a → a=(PinnedWord.value base (src.get f)).toNat) :
    run (body p base src out) f = some (out.put f (RecordPorts.data d mode bs)) := by
  have go := gather_eq src out (lanes p base) apart f (List.finRange _) (out.get f)
  simpa only [body,Layout.put_get,List.mem_finRange,if_true,lanes_eq p d mode base _ bytes modeEq live position] using go

end RegScript.NanoBase.ScanInput
