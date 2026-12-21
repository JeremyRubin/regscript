import RegScript.Nano.Encoding.ByteOutput
import RegScript.Nano.Circuit.InputFields
import RegScript.Nano.Program.CompiledMerkle

namespace RegScript.NanoBase.Candidate
open Std.Tactic.BVDecide ShaMessage CompiledMerkle

structure Selected where
  program : Bytes
  leafHash : Bytes
  deriving DecidableEq

def tapLeaf (program : Bytes) :=
  Host.tagged Hash.sha256 "TapLeaf" (0xda :: Host.varBytes program)

private def matchesRoot (script siblings leafHash : List ByteExpr) : Bit :=
  equal script (literal 0x52 :: literal 0x20 :: root siblings leafHash)

private theorem matches_eq (a : BVExpr.Assignment) (s path l : List ByteExpr) :
    flag a (matchesRoot s path l) = (s.map (byte a) == [0x52,0x20] ++
      Host.merkleRoot Hash.sha256 (path.map (byte a)) (l.map (byte a))) := by
  simp only [matchesRoot, equal_eq, List.map_cons, root_eq]
  rfl

def choose (p : Bit) (xs ys : List ByteExpr) := xs.zipWith (mux p) ys

theorem choose_eq (a : BVExpr.Assignment) (p : Bit) (xs ys : List ByteExpr)
    (h : xs.length = ys.length) :
    (choose p xs ys).map (byte a) = if flag a p then xs.map (byte a) else ys.map (byte a) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [choose]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      unfold choose at *
      simp only [List.zipWith_cons_cons, List.map_cons, mux_eq, ih ys h]
      split <;> rfl

/-- Flag bytes zero, one, and two mean failure, raw item, and decoded
item. The selected 32-byte leaf and program are copied to the front of
the receipt. Both candidates are authenticated independently. -/
def receipt (item path script extra : List ByteExpr) (decoded : ByteExpr) :=
  let lo := leaf item
  let hi := leaf extra
  let raw := matchesRoot script path lo
  let valid := band (same decoded (literal 1)) (matchesRoot script path hi)
  let tag := mux raw (literal 1) (mux valid (literal 2) (literal 0))
  tag :: choose raw lo hi ++ choose raw (item++extra) (extra++item)

def read (rawSize extraSize : Nat) (output : Bytes) : Option Selected := do
  let tag :: data := output | none
  let len ← if tag = 1 then some rawSize else if tag = 2 then some extraSize else none
  return ⟨(data.drop 32).take len, data.take 32⟩

theorem program_span (n k : Nat) (receipt : Bytes) (c : Selected) (ok : read n k receipt = some c) :
    ∃ len, c.program = (receipt.drop 33).take len := by
  cases receipt with
  | nil => simp [read] at ok
  | cons tag data =>
    unfold read at ok
    by_cases raw : tag = 1
    · simp [raw] at ok
      subst c
      exact ⟨n,rfl⟩
    · by_cases extra : tag = 2
      · simp [extra] at ok
        subst c; exact ⟨k,rfl⟩
      · simp [raw,extra] at ok

def spec (item path script : Bytes) (decoded : Option Bytes) : Option Selected :=
  if committed item path script then some ⟨item,tapLeaf item⟩ else do
    let extra ← decoded
    guard (committed extra path script)
    return ⟨extra,tapLeaf extra⟩

private theorem read_tag (n k : Nat) (tag : UInt8) (l chosen other : Bytes)
    (len : l.length = 32) (h : tag = 1 ∧ chosen.length = n ∨ tag = 2 ∧ chosen.length = k) :
    read n k (tag :: l ++ (chosen ++ other)) = some ⟨chosen,l⟩ := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [read, ←len]

theorem receipt_eq (a : BVExpr.Assignment) (item path script extra : List ByteExpr) (d : ByteExpr) :
    read item.length extra.length ((receipt item path script extra d).map (byte a)) =
      spec (item.map (byte a)) (path.map (byte a)) (script.map (byte a))
        (if byte a d = 1 then some (extra.map (byte a)) else none) := by
  have sz (bs : List ByteExpr) : (leaf bs).length = 32 := by
    simpa [Host.tagged] using congrArg List.length (leaf_eq a bs)
  have both : (item++extra).length = (extra++item).length := by simp [Nat.add_comm]
  have lit (b : UInt8) : byte a (literal b) = b := rfl
  simp only [receipt, List.map_cons, List.map_append, mux_eq, band_eq, same_eq, matches_eq, leaf_eq,
    lit, choose_eq a _ _ _ ((sz _).trans (sz _).symm),
    choose_eq a _ (item++extra) (extra++item) both, List.map_append]
  unfold spec committed tapLeaf
  split <;> rename_i raw
  · apply read_tag
    · exact Hash.sha256_length _
    · exact Or.inl ⟨rfl,by simp⟩
  · by_cases present : byte a d = 1
    · simp [present, guard, failure]
      split
      · apply read_tag
        · exact Hash.sha256_length _
        · exact Or.inr ⟨rfl,by simp⟩
      · rfl
    · simp [present, read]

theorem tag_value (a : BVExpr.Assignment) (item path script extra : List ByteExpr) (d : ByteExpr) :
    byte a ((receipt item path script extra d).headD (literal 0)) =
      if committed (item.map (byte a)) (path.map (byte a)) (script.map (byte a)) then 1 else
      if byte a d = 1 ∧ committed (extra.map (byte a)) (path.map (byte a)) (script.map (byte a)) then 2 else 0 := by
  let raw := matchesRoot script path (leaf item)
  let extraOk := matchesRoot script path (leaf extra)
  change byte a (mux raw (literal 1) (mux (band (same d (literal 1)) extraOk) (literal 2) (literal 0))) = _
  have hr : flag a raw = committed (item.map (byte a)) (path.map (byte a)) (script.map (byte a)) := by
    rw [show flag a raw = _ from matches_eq a script path (leaf item),leaf_eq]; rfl
  have he : flag a extraOk = committed (extra.map (byte a)) (path.map (byte a)) (script.map (byte a)) := by
    rw [show flag a extraOk = _ from matches_eq a script path (leaf extra),leaf_eq]; rfl
  have lit (b : UInt8) : byte a (literal b) = b := rfl
  rw [mux_eq,mux_eq,band_eq,same_eq,hr,he]
  simp only [lit,Bool.and_eq_true,beq_iff_eq]

theorem raw_tag (a : BVExpr.Assignment) (item path script extra : List ByteExpr) (d : ByteExpr) :
    (byte a ((receipt item path script extra d).headD (literal 0)) == 1) =
      committed (item.map (byte a)) (path.map (byte a)) (script.map (byte a)) := by
  let raw := matchesRoot script path (leaf item)
  let good := band (same d (literal 1)) (matchesRoot script path (leaf extra))
  change (byte a (mux raw (literal 1) (mux good (literal 2) (literal 0))) == 1) = _
  have h : flag a raw = committed (item.map (byte a)) (path.map (byte a)) (script.map (byte a)) := by
    dsimp only [raw]; rw [matches_eq, leaf_eq]; rfl
  rw [← h, mux_eq, mux_eq]
  have lit (b : UInt8) : byte a (literal b) = b := rfl
  simp only [lit]
  cases flag a raw <;> cases flag a good <;> decide

private def wires (widths : Fin 5 → Nat) :=
  let f := InputFields.field widths
  receipt (f 0) (f 1) (f 2) (f 3) ((f 4).headD (literal 0))

def circuit (widths : Fin 5 → Nat) := Circuit.wordProgram (ByteOutput.pack (wires widths))

private def slots (item path script : Bytes) (decoded : Option Bytes) : Fin 5 → Bytes :=
  fun i => (#v[item,path,script,decoded.getD [],[if decoded.isSome then 1 else 0]] : Vector Bytes 5)[i]

def evaluate (item path script : Bytes) (decoded : Option Bytes) : Option Selected :=
  let vs := slots item path script decoded
  let widths := fun i => (vs i).length
  let p := circuit widths
  read item.length (decoded.getD []).length
    (ByteOutput.read (wires widths).length (p.compute (assignment (InputFields.bytes vs))))

private theorem wires_eq (item path script : Bytes) (decoded : Option Bytes) :
    let vs := slots item path script decoded
    let w := fun i => (vs i).length
    let a := assignment (InputFields.bytes vs)
    read item.length (decoded.getD []).length ((wires w).map (byte a)) = spec item path script decoded := by
  let vs := slots item path script decoded
  let a := assignment (InputFields.bytes vs)
  let w := fun i => (vs i).length
  let f := InputFields.field w
  have val (i : Fin 5) : (f i).map (byte a) = vs i := InputFields.field_eq vs i
  have sz (i : Fin 5) : (f i).length = (vs i).length := by simpa using congrArg List.length (val i)
  have d : byte a ((f 4).headD (literal 0)) = if decoded.isSome then 1 else 0 := by
    rw [← List.headD_map (f := byte a), val]; rfl
  change read item.length (decoded.getD []).length ((receipt (f 0) (f 1) (f 2) (f 3) _).map (byte a)) = _
  rw [← show (f 0).length = item.length from sz 0,
    ← show (f 3).length = (decoded.getD []).length from sz 3, receipt_eq, d, val, val, val, val]
  cases decoded <;> rfl

theorem evaluate_eq (item path script : Bytes) (decoded : Option Bytes) :
    evaluate item path script decoded = spec item path script decoded := by
  unfold evaluate circuit
  dsimp only
  rw [Circuit.compute_eq, ByteOutput.read_eq]
  exact wires_eq ..

theorem circuit_eq (item path script : Bytes) (decoded : Option Bytes) :
    let vs := slots item path script decoded
    let w := fun i => (vs i).length
    let p := circuit w
    let extract := fun bits => read item.length (decoded.getD []).length (ByteOutput.read (wires w).length bits)
    (run p.body (p.input (assignment (InputFields.bytes vs)))).map (fun f => extract (p.read f)) =
      some (spec item path script decoded) := by
  let vs := slots item path script decoded
  let w := fun i => (vs i).length
  let p := circuit w
  let a := assignment (InputFields.bytes vs)
  let extract := fun bits => read item.length (decoded.getD []).length (ByteOutput.read (wires w).length bits)
  have h := Circuit.wordProgram_eq (ByteOutput.pack (wires w)) a
  change (run p.body (p.input a)).map p.read = _ at h
  change (run p.body (p.input a)).map (fun f => extract (p.read f)) = _
  rw [← Function.comp_def (f := extract), ← Option.map_map, h, Option.map_some]
  apply congrArg some
  unfold extract
  rw [ByteOutput.read_eq]
  exact wires_eq ..

end RegScript.NanoBase.Candidate
