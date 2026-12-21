import RegScript.CSource.Hash.PathBuffers
import RegScript.ReleaseHashRounds

namespace RegScript.CSource.PathLoop
open HashExec

/-- At height h = level + 1, the offset calculation in unsigned
arithmetic starts exactly after the first level siblings. -/
theorem offset_eq (level size : Nat) (h : UInt32) (atLevel : h.toNat = level+1)
    (bound : level+1 ≤ 127) (small : size ≤ 32) :
    ((h - HashPath.rules.loop.offset.toUInt32) * size.toUInt32).toNat = level * size := by
  have positive : 1 ≤ h := by rw [UInt32.le_iff_toNat_le,atLevel]; simp
  have fits : size.toUInt32.toNat = size := UInt32.toNat_ofNat_of_lt' (by change size < 2^32; omega)
  have product := Nat.mul_le_mul (by omega : level ≤ 126) small
  rw [HashPath.rounds]
  change ((h - 1) * size.toUInt32).toNat = _
  rw [UInt32.toNat_mul,UInt32.toNat_sub_of_le _ _ positive,atLevel,fits,show (1 : UInt32).toNat = 1 by rfl,
    Nat.add_sub_cancel,Nat.mod_eq_of_lt (by omega)]

def Scratch.advance (s : Scratch) (width level : Nat) : Scratch :=
  {s with index := s.index >>> 1, height := HashScratch.put s.height width (level+1)}

theorem Valid.advance {s : Scratch} {width : Nat} (ok : Valid width s) (level : Nat) :
    Valid width (s.advance width level) :=
  ⟨ok.height.store _,ok.address,ok.current⟩

theorem parent_eq (ctx : VM.Context) (pre siblings original : Bytes)
    (width size level : Nat) (h : UInt32) (s : Scratch) (ok : Valid width s)
    (lo : 1 ≤ width) (hi : width ≤ 8) (small : size ≤ 32)
    (atLevel : h.toNat = level+1) (bound : level+1 ≤ 127)
    (slice : level * size + size ≤ siblings.length) :
    parent HashPath.rules.loop ctx pre siblings original width size h s =
      some ((PathRounds.parent ctx pre width size level s.index
        (s.node original size) ((siblings.drop (level * size)).take size)).map
          ((s.advance width level).written width size)) := by
  have cast : h.toUInt8 = (level+1).toUInt8 := by
    rw [← UInt8.toNat_inj,UInt32.toNat_toUInt8,atLevel]
    rfl
  have inside : width - 1 < s.height.length := by rw [ok.height.capacity]; omega
  have written : (s.advance width level).height.take width =
      List.replicate (width-1) 0 ++ [(level+1).toUInt8] := ok.height.read lo hi _
  rw [parent,offset_eq _ _ _ atLevel bound small,HashPath.rounds]
  simp only [guard,slice,lo,inside,cast,show 1 < 64 by decide,and_self,↓reduceIte,pure_bind]
  change finish ctx pre width size 5 _ _ (s.advance width level) = _
  rw [finish_eq _ _ _ _ _ _ _ _ (ok.advance level) hi small (by decide)]
  rw [written,PathRounds.parent,HashPath.rounds,HashPath.first.1,
    WordStore.pathBytes_eq _ _ hi]
  simp only [Option.bind_eq_bind,Option.bind_some,PathRounds.inputs_eq,Scratch.advance]
  cases (s.index &&& 1 != 0) <;> rfl

theorem initial_ok (index : UInt64) (address current : Bytes) (width : Nat)
    (hi : width ≤ 8) (a : address.length = 8) (c : current.length = 32) :
    Valid width (initial HashPath.rules index address current) := by
  rw [initial,HashPath.first.1]
  exact ⟨HashScratch.Counter.initial width hi,a,c⟩

/-- A leaf hashes the unshifted address and the original node, with
zero height and no fifth span. -/
theorem leaf_eq (ctx : VM.Context) (pre original : Bytes) (width size index : Nat)
    (address current : Bytes) (hi : width ≤ 8) (small : size ≤ 32)
    (a : address.length = 8) (c : current.length = 32) :
    let s := initial HashPath.rules index.toUInt64 address current
    finish ctx pre width size HashPath.rules.leafCount original [] s =
      some ((ReleaseHashRounds.leaf ctx pre width size index original).map
        (s.written width size)) := by
  intro s
  have zero : s.height.take width = VM.bigEndian 0 width := by
    simp only [s,initial,HashPath.first.1]
    change (List.replicate 8 (0 : UInt8)).take width = _
    rw [List.take_replicate,Nat.min_eq_left hi]
    simp [VM.bigEndian,List.map_const']
  rw [finish_eq _ _ _ _ _ _ _ _ (initial_ok _ _ _ _ hi a c) hi small
    (by rw [HashPath.first.2]; decide),zero,ReleaseHashRounds.leaf,HashPath.first.2,
    WordStore.pathBytes_eq _ _ hi]
  rfl

theorem parent_length {ctx : VM.Context} {pre node sibling next : Bytes}
    {width size level : Nat} {index : UInt64} (small : size ≤ 32)
    (hit : PathRounds.parent ctx pre width size level index node sibling = some next) :
    next.length = size := by
  unfold PathRounds.parent at hit
  obtain ⟨_,_,got⟩ := Option.bind_eq_some_iff.mp hit
  exact HashScratch.prefix_length small got

theorem leaf_length {ctx : VM.Context} {pre original next : Bytes}
    {width size index : Nat} (small : size ≤ 32)
    (hit : ReleaseHashRounds.leaf ctx pre width size index original = some next) :
    next.length = size := by
  unfold ReleaseHashRounds.leaf at hit
  obtain ⟨_,_,got⟩ := Option.bind_eq_some_iff.mp hit
  exact HashScratch.prefix_length small got

end RegScript.CSource.PathLoop
