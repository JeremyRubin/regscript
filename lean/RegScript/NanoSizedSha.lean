import RegScript.Nano.Hashing.ShaPadding
import RegScript.Nano.Admission.HeaderFacts

namespace RegScript.NanoBase.SizedSha
open Std.Tactic.BVDecide CompiledMerkle ShaMessage
abbrev State := Sha256Core.State ShaBlock.Word

private def words (payload : Array ByteExpr) (len : Length) (block : Nat) : Vector ShaBlock.Word 16 :=
  Vector.ofFn fun i =>
    let b := wireByte payload len block
    let k := 4*i.val
    ShaMessage.join (b k) (b (k+1)) (b (k+2)) (b (k+3))

private theorem words_eq (payload : List ByteExpr) (len : Length) (j : Nat) (a : BVExpr.Assignment)
    (fits : (len.eval a).toNat ≤ payload.length) (active : j<blocks (len.eval a).toNat) :
    ((words payload.toArray len j).map (ShaBlock.value a)) =
      Sha256Frame.blockWords 0 Sha256Frame.bigWord (padded ((payload.map (byte a)).take (len.eval a).toNat)).toArray j := by
  apply Vector.ext
  intro i hi
  simp only [words,Vector.getElem_map,Vector.getElem_ofFn,ShaMessage.join_eq,Sha256Frame.blockWords,
    List.getElem?_toArray,Nat.add_assoc]
  rw [wireByte_eq payload len j (4*i) a fits active (by omega),
    wireByte_eq payload len j (4*i+1) a fits active (by omega),
    wireByte_eq payload len j (4*i+2) a fits active (by omega),
    wireByte_eq payload len j (4*i+3) a fits active (by omega)]

private def selectState (cond : Bit) (s prev : State) : State :=
  let choose := HeaderFacts.select cond
  ⟨choose s.a prev.a,choose s.b prev.b,choose s.c prev.c,choose s.d prev.d,
   choose s.e prev.e,choose s.f prev.f,choose s.g prev.g,choose s.h prev.h⟩

private theorem select_eq (cond : Bit) (s prev : State) (a : BVExpr.Assignment) :
    (selectState cond s prev).map (ShaBlock.value a) =
      if flag a cond then s.map (ShaBlock.value a) else prev.map (ShaBlock.value a) := by
  unfold selectState Sha256Core.State.map ShaBlock.value
  simp only [HeaderFacts.select_eq]
  split <;> rfl

private def advance (payload : Array ByteExpr) (len : Length) (s : State) (j : Nat) :=
  let computed := Sha256Core.block ShaBlock.ops s (words payload len j).toArray
  if j=0 then computed else selectState (atLeast (64*j-8) len) computed s

private def step (s : Sha256Core.State UInt32) (w : Vector UInt32 16) :=
  Sha256Core.block (Hash.blockWords Hash.nativeWords) s w.toArray

private theorem advance_eq (payload : List ByteExpr) (len : Length) (s : State) (j : Nat) (a : BVExpr.Assignment)
    (fits : (len.eval a).toNat ≤ payload.length) :
    let source := (payload.map (byte a)).take (len.eval a).toNat
    (advance payload.toArray len s j).map (ShaBlock.value a) =
      if j < blocks (len.eval a).toNat then step (s.map (ShaBlock.value a))
        (Sha256Frame.blockWords 0 Sha256Frame.bigWord (padded source).toArray j)
      else s.map (ShaBlock.value a) := by
  let computed := Sha256Core.block ShaBlock.ops s (words payload.toArray len j).toArray
  have comp (used : j<blocks (len.eval a).toNat) : computed.map (ShaBlock.value a) =
      step (s.map (ShaBlock.value a)) (Sha256Frame.blockWords 0 Sha256Frame.bigWord
        (padded ((payload.map (byte a)).take (len.eval a).toNat)).toArray j) := by
    unfold computed
    rw [(ShaBlock.preserves a).block_eq,← Vector.toArray_map,words_eq payload len j a fits used]; rfl
  by_cases first : j=0
  · have used : j<blocks (len.eval a).toNat := by unfold blocks; omega
    dsimp only
    rw [if_pos used,advance,if_pos first]; exact comp used
  · have on : 64*j-8 ≤ (len.eval a).toNat ↔ j<blocks (len.eval a).toNat := by unfold blocks; omega
    simp only [advance,first,if_false,select_eq,atLeast_eq,decide_eq_true_eq,on]
    split
    · exact comp (by assumption)
    · rfl

private def state (payload : List ByteExpr) (len : Length) :=
  (List.range (blocks payload.length)).foldl (advance payload.toArray len) (Sha256Frame.initial.map ShaBlock.ops.literal)

private theorem state_eq (payload : List ByteExpr) (len : Length) (a : BVExpr.Assignment)
    (fits : (len.eval a).toNat ≤ payload.length) :
    (state payload len).map (ShaBlock.value a) =
      Sha256Frame.process id Sha256Frame.bigWord step Sha256Frame.initial ((payload.map (byte a)).take (len.eval a).toNat) := by
  let n := (len.eval a).toNat
  let source := (payload.map (byte a)).take n
  let bytes := (padded source).toArray
  let real := fun (s : Sha256Core.State UInt32) j => step s (Sha256Frame.blockWords 0 Sha256Frame.bigWord bytes j)
  let init := Sha256Frame.initial.map ShaBlock.ops.literal
  have end_ : source.length = n := by simp [source,Nat.min_eq_left fits,n]
  have size : bytes.size/64 = blocks n := by simp [bytes,size_padded,end_]
  have fold (k : Nat) :
      ((List.range k).foldl (advance payload.toArray len) init).map (ShaBlock.value a) =
        (List.range (min k (blocks n))).foldl real Sha256Frame.initial := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,advance_eq _ _ _ _ a fits]
      by_cases used : k<blocks n
      · rw [if_pos used, Nat.min_eq_left (by omega : k+1≤blocks n), List.range_succ, List.foldl_append,
          List.foldl_cons,List.foldl_nil,ih,Nat.min_eq_left (Nat.le_of_lt used)]
      · rw [if_neg used,ih,Nat.min_eq_right (by omega : blocks n ≤ k),Nat.min_eq_right (by omega : blocks n≤k+1)]
  have cap : blocks n ≤ blocks payload.length := by unfold blocks; omega
  rw [state,fold,Nat.min_eq_right cap]
  unfold Sha256Frame.process
  simp only [List.map_id, id_eq]
  change _ = (List.range (bytes.size / 64)).foldl real Sha256Frame.initial
  rw [size]

/-- SHA-256 of a bounded span. The uint32 length is an input word.
Each capacity block contributes just one compression graph, regardless
of how many distinct lengths could terminate in that block. -/
def digest (payload : List ByteExpr) (length : Length) := ShaBlock.join (state payload length)

theorem digest_eq (payload : List ByteExpr) (length : Length) (a : BVExpr.Assignment)
    (fits : (length.eval a).toNat ≤ payload.length) :
    ShaMessage.decode ((digest payload length).eval a) =
      Hash.sha256 ((payload.map (byte a)).take (length.eval a).toNat) := by
  rw [digest,ShaBlock.join_eq,ShaMessage.decode,ShaBlock.unpack_encoding,state_eq _ _ a fits]
  exact (Hash.sha256WithBlock_as_plan step _).symm

/-- Big-endian hash bytes for chaining a variable-length leaf into a
TapBranch or comparing it to a spent-output commitment. -/
def digestBytes (payload : List ByteExpr) (len : Length) : List ByteExpr :=
  let s := state payload len
  [s.a,s.b,s.c,s.d,s.e,s.f,s.g,s.h].flatMap fun w =>
    ((List.range 4).map fun i => BVExpr.extract (8*i) 8 w).reverse

theorem digestBytes_eq (payload : List ByteExpr) (len : Length) (a : BVExpr.Assignment)
    (fits : (len.eval a).toNat ≤ payload.length) :
    (digestBytes payload len).map (byte a) = Hash.sha256 ((payload.map (byte a)).take (len.eval a).toNat) := by
  rw [← digest_eq payload len a fits,digest,ShaBlock.join_eq,ShaMessage.decode,ShaBlock.unpack_encoding]
  simp only [digestBytes,Sha256Frame.digestBytes,Sha256Core.State.map,List.flatMap_cons,
    List.flatMap_nil,List.map_append,List.map_reverse,List.map_map]
  rfl

def program (payload : List ByteExpr) (length : Length) := Circuit.wordProgram (digest payload length)

theorem program_eq (payload : List ByteExpr) (length : Length) (a : BVExpr.Assignment)
    (fits : (length.eval a).toNat ≤ payload.length) :
    let p := program payload length
    (run p.body (p.input a)).map (ShaMessage.decode ∘ p.read) =
      some (Hash.sha256 ((payload.map (byte a)).take (length.eval a).toNat)) := by
  dsimp only [program]
  rw [← Option.map_map,Circuit.wordProgram_eq,Option.map_some,digest_eq _ _ a fits]

end RegScript.NanoBase.SizedSha
