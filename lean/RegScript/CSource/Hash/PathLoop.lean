import RegScript.CSource.Hash.PathStep

namespace RegScript.CSource.PathLoop
open HashExec

/-- The caller distinguishes a borrowed node from a computed one.
Include both unused suffixes to show no write crosses either span. -/
structure Result where
  node : Bytes
  copied : Bool
  addressTail : Bytes
  currentTail : Bytes

def observe (original : Bytes) (width size : Nat) (s : Scratch) : Result :=
  ⟨s.node original size,s.copied,s.address.drop width,s.current.drop size⟩

def outcome (s : Scratch) (width size remaining : Nat) (root : Bytes) : Result :=
  ⟨root,if remaining = 0 then s.copied else true,s.address.drop width,s.current.drop size⟩

theorem outcome_write (s : Scratch) (width size n : Nat) {bs : Bytes} (len : bs.length = size) :
    outcome (s.written width size bs) width size n = outcome s width size (n+1) := by
  funext root
  simp only [outcome,Scratch.written,List.drop_left' len,List.drop_left' (VM.bigEndian_length _ _),
    ite_self,Nat.succ_ne_zero,↓reduceIte]

theorem loop_eq (ctx : VM.Context) (pre siblings original : Bytes)
    (width size depth : Nat) (lo : 1 ≤ width) (hi : width ≤ 8) (small : size ≤ 32)
    (limit : depth ≤ 127) (bulk : siblings.length = depth * size)
    (n level : Nat) (h : UInt32) (s : Scratch) (ok : Valid width s)
    (atLevel : h.toNat = level+1) (remaining : level+n = depth) :
    (loop HashPath.rules.loop ctx pre siblings original width size depth h n s).map
        (Option.map (observe original width size)) =
      some ((PathRounds.walk ctx pre siblings width size n level s.index (level * size)
        (s.node original size)).map (outcome s width size n)) := by
  induction n generalizing level h s with
  | zero =>
    have done : depth < h.toNat := by omega
    rw [loop,PathRounds.walk,guard,if_pos done]
    rfl
  | succ n ih =>
    have more : ¬depth < h.toNat := by omega
    have slice : level * size + size ≤ siblings.length := by
      rw [bulk,← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have inc : (h+1).toNat = level+1+1 := by
      rw [UInt32.toNat_add,atLevel,show (1 : UInt32).toNat = 1 by rfl,Nat.mod_eq_of_lt (by omega)]
    rw [loop,if_neg more,parent_eq _ _ _ _ _ _ _ _ _ ok lo hi small atLevel (by omega) slice,
      PathRounds.walk]
    cases hit : PathRounds.parent ctx pre width size level s.index (s.node original size)
        ((siblings.drop (level * size)).take size) with
    | none => rfl
    | some bs =>
      have len := parent_length small hit
      have next := ih (level+1) (h+1) _ ((ok.advance level).write hi small len) inc (by omega)
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      rw [outcome_write _ _ _ _ len] at next
      simp only [Scratch.node,Scratch.written,Scratch.advance,↓reduceIte,
        List.take_left' len,Nat.succ_mul] at next
      exact next

def reference (ctx : VM.Context) (pre siblings original : Bytes)
    (width size index depth leaf : Nat) : Option Bytes := do
  let start ← if leaf = 0 then some original else ReleaseHashRounds.leaf ctx pre width size index original
  ReleaseHashRounds.path true ctx pre width size index depth start siblings

/-- For all initial contents of address and current, the observable
node is the one computed by the reference walk. A positive depth or
the optional leaf switches the writer to the scratch buffer. -/
theorem run_eq (ctx : VM.Context) (pre siblings original : Bytes)
    (width size index depth leaf : Nat) (address current : Bytes)
    (lo : 1 ≤ width) (hi : width ≤ 8) (small : size ≤ 32) (fits : index < 256^width)
    (limit : depth ≤ 127) (bulk : siblings.length = depth * size)
    (a : address.length = 8) (c : current.length = 32) :
    (run PathCode.code ctx pre siblings original width size depth leaf index.toUInt64 address current).map
        (Option.map (observe original width size)) =
      some ((reference ctx pre siblings original width size index depth leaf).map fun root =>
        ⟨root,if depth = 0 ∧ leaf = 0 then false else true,address.drop width,current.drop size⟩) := by
  let s := initial HashPath.rules index.toUInt64 address current
  have ok : Valid width s := initial_ok _ _ _ _ hi a c
  have first : HashPath.rules.loop.start.toUInt32.toNat = 0+1 := by rw [HashPath.rounds]; rfl
  have enough : size ≤ 520 := by omega
  rw [PathCode.code_eq,run,reference]
  simp only [ReleaseHashRounds.path,guard,lo,hi,enough,fits,limit,bulk,and_self,↓reduceIte,
    pure_bind,PathRounds.run]
  by_cases flag : leaf = 0
  · simp only [flag,↓reduceIte,Option.bind_eq_bind,Option.bind_some,and_true]
    have result := loop_eq ctx pre siblings original width size depth lo hi small limit bulk
      depth 0 _ s ok first (Nat.zero_add _)
    rw [Nat.zero_mul] at result
    exact result
  · simp only [if_neg flag,leaf_eq _ _ _ _ _ _ _ _ hi small a c]
    cases hit : ReleaseHashRounds.leaf ctx pre width size index original with
    | none => rfl
    | some bs =>
      have len := leaf_length small hit
      have result := loop_eq ctx pre siblings original width size depth lo hi small limit bulk
        depth 0 _ _ (ok.write hi small len) first (Nat.zero_add _)
      rw [outcome_write _ _ _ _ len,Nat.zero_mul] at result
      simp only [Scratch.node,Scratch.written,↓reduceIte,List.take_left' len] at result
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,flag,and_false,↓reduceIte]
      exact result

/-- Outer failure aborts the opcode. On success an absent replacement
retains the input span, including its original address. -/
def execute (ctx : VM.Context) (pre siblings original : Bytes)
    (width size index depth leaf : Nat) : Option (Option Bytes) := do
  let s ← (run PathCode.code ctx pre siblings original width size depth leaf index.toUInt64
    (List.replicate 8 0) (List.replicate 32 0)).join
  return if s.copied then some (s.current.take size) else none

theorem execute_eq (ctx : VM.Context) (pre siblings original : Bytes)
    (width size index depth leaf : Nat) (lo : 1 ≤ width) (hi : width ≤ 8)
    (small : size ≤ 32) (fits : index < 256^width) (limit : depth ≤ 127)
    (bulk : siblings.length = depth * size) :
    execute ctx pre siblings original width size index depth leaf =
      (reference ctx pre siblings original width size index depth leaf).map fun root =>
        if depth = 0 ∧ leaf = 0 then none else some root := by
  have result := run_eq ctx pre siblings original width size index depth leaf
    (List.replicate 8 0) (List.replicate 32 0) lo hi small fits limit bulk
    List.length_replicate List.length_replicate
  let replacement (r : Result) := if r.copied then some r.node else none
  have project (v : Option (Option Scratch)) :
      (do
        let s ← v.join
        return if s.copied then some (s.current.take size) else none) =
      (v.map (Option.map (observe original width size))).join.map replacement := by
    rcases v with _ | (_ | s)
    · rfl
    · rfl
    · cases flag : s.copied <;> simp [replacement,observe,Scratch.node,flag]
  rw [execute,project,result,Option.join_some,Option.map_map]
  by_cases raw : depth = 0 ∧ leaf = 0 <;>
    simp only [Function.comp_def,replacement,raw,and_self,↓reduceIte,Bool.false_eq_true]

end RegScript.CSource.PathLoop
