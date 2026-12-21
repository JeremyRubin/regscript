import RegScript.Nano.Control.RecordTape
import RegScript.Nano.Scan.Space

namespace RegScript.NanoBase.ScanInput
open ReleaseControl ProgramTokens CandidateProbe

/-- Directory words are little endian. The extra free word is the
saturated subtraction of the saved arena end supplied by ScanSpace. -/
structure Pins (n m : Nat) where
  bytes : Fin n → Fin 8 → Fin m
  banks : Fin 32 → Fin m
  routines : Fin 32 → Fin m
  free : Fin 32 → Fin m
  mode : Fin m

inductive Signal (m : Nat) where
  | literal (b : Bool)
  | pin (i : Fin m)
  | equal (pins : Fin 32 → Fin m) (val : Nat)

def Signal.read (f : Frame m) : Signal m → Bool
  | .literal b => b
  | .pin i => f i
  | .equal p v => decide (∀ i, f (p i)=v.testBit i.val) && decide (v<2^32)

private def test (p : Fin 32 → Fin m) (v : Nat) (yes no : Body m) : List (Fin 32) → Body m
  | [] => yes
  | i::is =>
    let next := test p v yes no is
    if v.testBit i.val then .branch (p i) next no else .branch (p i) no next

private theorem test_eq (p : Fin 32 → Fin m) (v : Nat) (yes no : Body m) (f : Frame m) (is : List (Fin 32)) :
    run (test p v yes no is) f = if ∀ i ∈ is, f (p i)=v.testBit i.val then run yes f else run no f := by
  induction is with
  | nil => simp [test]
  | cons i is ih =>
    cases a : v.testBit i.val <;> cases b : f (p i) <;> simp [test,a,b,run,ih]

private def writeBit (dst : Fin m) : Signal m → Body m
  | .literal b => .literal dst b
  | .pin i => copyBit dst i
  | .equal p v => if v<2^32 then test p v (.literal dst true) (.literal dst false) (List.finRange 32) else .literal dst false

private theorem writeBit_eq (dst : Fin m) (sig : Signal m) (f : Frame m) :
    run (writeBit dst sig) f = some (fun i => if i=dst then sig.read f else f i) := by
  cases sig with
  | literal b => rfl
  | pin j => exact copyBit_eq ..
  | equal p v =>
    by_cases room : v<2^32
    · rw [writeBit,if_pos room,test_eq]
      simp only [List.mem_finRange,true_implies,Signal.read,decide_eq_true room,Bool.and_true,run]
      split <;> rename_i h <;> simp [h]
    · simp [writeBit,room,Signal.read,run]

private def relabel (l : Layout m k) : Signal m → Signal k
  | .literal b => .literal b
  | .pin p => .pin (l.pin p)
  | .equal p v => .equal (fun i => l.pin (p i)) v

private theorem relabel_eq (l : Layout m k) (sig : Signal m) (f : Frame k) :
    (relabel l sig).read f = sig.read (l.get f) := by cases sig <;> rfl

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

private def lanes (p : Pins n m) : Fin (RecordPorts.inputs n) → Signal m :=
  pair (pair (octets fun r i => if h : r.val<n then .pin (p.bytes ⟨r.val,h⟩ i) else .literal false)
    (pair (fun r => .equal p.routines r.val) (pair (fun i => .pin (p.banks i)) (fun i => .pin (p.free i)))))
    (pair (fun i => if h : i.val<32 then .pin (p.routines ⟨i.val,h⟩) else .literal false)
      (fun i => if i=0 then .pin p.mode else .literal false))

private theorem equals (p : Fin 32 → Fin m) (f : Frame m) (r v : Nat) (small : r<2^32)
    (pins : ∀ i, f (p i)=r.testBit i.val) : (Signal.equal p v).read f = decide (v=r) := by
  by_cases room : v<2^32
  · have eqn : (∀ i : Fin 32, r.testBit i.val=v.testBit i.val) ↔ v=r := by
      constructor
      · intro h
        have bits : BitVec.ofNat 32 r = BitVec.ofNat 32 v := by
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          rw [BitVec.getLsbD_ofNat,BitVec.getLsbD_ofNat]
          simp only [hi,decide_true,Bool.true_and]; exact h ⟨i,hi⟩
        have nums := congrArg BitVec.toNat bits
        simpa [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt room] using nums.symm
      · rintro rfl; simp
    simp only [Signal.read,pins,eqn,decide_eq_true room,Bool.and_true]
  · have ne : v≠r := by omega
    simp [Signal.read,room,ne]

theorem lanes_eq {bs : Bytes} (p : Pins bs.length m) (d : Directory) (mode : Bool) (f : Frame m)
    (bytes : ∀ i j, f (p.bytes i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : f p.mode=mode) (banks : d.banks.length≤256) (small : d.routines.length<2^32)
    (bankEq : ∀ i, f (p.banks i)=d.banks.length.testBit i.val)
    (countEq : ∀ i, f (p.routines i)=d.routines.length.testBit i.val)
    (free : ∀ i, f (p.free i)=(min (520000-d.bankBytes) 1020).testBit i.val) :
    (fun i => (lanes p i).read f) = RecordPorts.data d mode bs := by
  simp only [lanes,pair_read,octets_read,RecordPorts.data,BatchRecord.data]
  congr 1
  · congr 1
    · apply congrArg Compile.pack
      funext r i
      by_cases h : r.val<bs.length
      · simp [h,Signal.read,bytes]
      · simp [h,Signal.read]
    · congr 1
      · funext r; exact equals _ _ _ _ small countEq
      · congr 1
        · funext i; simpa [Signal.read,BatchRecord.clampWord,Nat.min_eq_left banks] using bankEq i
        · funext i; exact free i
  · congr 1
    · funext i
      by_cases h : i.val<32
      · simp [h,Signal.read,countEq,Nat.min_eq_left (Nat.le_of_lt small)]
      · have no : d.routines.length.testBit i.val=false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [h,Signal.read,no,Nat.min_eq_left (Nat.le_of_lt small)]
    · funext i; by_cases h : i=0 <;> simp [h,Signal.read,modeEq]

def body (p : Pins n m) (src : Layout m k) (out : Layout (RecordPorts.inputs n) k) :=
  gather src out (lanes p) (List.finRange _)

theorem body_eq {bs : Bytes} (p : Pins bs.length m) (src : Layout m k) (out : Layout (RecordPorts.inputs bs.length) k)
    (d : Directory) (mode : Bool) (f : Frame k) (apart : ∀ i, out.localPin (src.pin i)=none)
    (bytes : ∀ i j, src.get f (p.bytes i j)=bs[i.val].toBitVec.getLsbD j.val)
    (modeEq : src.get f p.mode=mode) (banks : d.banks.length≤256) (small : d.routines.length<2^32)
    (bankEq : ∀ i, src.get f (p.banks i)=d.banks.length.testBit i.val)
    (countEq : ∀ i, src.get f (p.routines i)=d.routines.length.testBit i.val)
    (free : ∀ i, src.get f (p.free i)=(min (520000-d.bankBytes) 1020).testBit i.val) :
    run (body p src out) f = some (out.put f (RecordPorts.data d mode bs)) := by
  have go := gather_eq src out (lanes p) apart f (List.finRange _) (out.get f)
  simpa only [body,Layout.put_get,List.mem_finRange,if_true,lanes_eq p d mode _ bytes modeEq banks small bankEq countEq free] using go

end RegScript.NanoBase.ScanInput
