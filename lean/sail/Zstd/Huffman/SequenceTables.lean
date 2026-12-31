import Zstd.Huffman.SequenceCursor
import Zstd.Sequence.Header
import Zstd.Sequence.Lookup

/-! Install the three tables and enter the symbol loop at +958.
    The cursor stores, spills, states, log fields and table workspace
    are the only permitted changes. In particular the Huffman cursors
    at stack offsets 112..187 are still live. -/

namespace RegScript.RV64.SailProof.ZstdOp.Block.Sequences

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

open Verifier

def Retained (u : Registers) (work : Nat) (m z : RAM) :=
  ∀ i, (i < sp u-320 ∨ sp u ≤ i) → (i < sp u+16 ∨ sp u+24 ≤ i) →
    (i < sp u+48 ∨ sp u+96 ≤ i) → (i < sp u+192 ∨ sp u+208 ≤ i) →
    (i < u 10+12 ∨ u 10+24 ≤ i) → i ≠ u 10+36 →
    (i < work ∨ work+5120 ≤ i) → z i = m i

def Started (domain : Nat → Prop) (u : Registers) (work : Nat) (m : RAM) (n count : Nat)
    (decoded : Option SequenceStart) (s : Cpu) : Prop :=
  match decoded with
  | none => ∃ k r z, Fixed u r ∧ Retained u work m z ∧ Link.AtPC text domain s k (ZstdPC.block+502) r z
  | some q => q.Bounds ∧ q.count = count ∧ q.input.size ≤ 131072 ∧
    ∃ k r z, LoopRegs u r work (u 14-n) q ∧
      StateSlots u work z q.input q.tables q.ll q.off q.ml ∧
      readLE z 1 (u 10+36) = 1 ∧ Retained u work m z ∧
      Link.AtPC text domain s k (ZstdPC.block+958) r z

variable {domain : Nat → Prop} {s : Cpu} {u v t : Registers} {m z : RAM} {input : ByteArray}
  {base n work fuel : Nat} {parse : Table.Parser}

private theorem retain (stable : Stable u m work z (setup u m input base n)) :
    Retained u work m z := by
  intro i stack _ _ cursor frame _ table
  exact (stable i stack cursor frame table).trans (advanced.outside _ _ _ _ _ cursor)

private theorem Retained.start (keep : Retained u work m z) (t : Registers) :
    Retained u work m (startRAM u t z) := by
  intro i stack spill states cursor frame flag table
  exact (startRAM.outside _ _ _ _ (by omega) (by omega) flag).trans
    (keep i stack spill states cursor frame flag table)

private theorem Retained.loop (keep : Retained u work m z) (t : Registers) (q : SequenceStart) :
    Retained u work m (loopRAM u t z q) := by
  intro i stack spill states cursor frame flag table
  exact (statesRAM.outside _ _ _ _ _ _ _ spill (by omega)).trans
    (keep.start t i stack spill states cursor frame flag table)

private theorem installed (region : Region domain u m work) (t : Registers) (q : SequenceStart) :
    readLE (loopRAM u t z q) 1 (u 10+36) = 1 := by
  have := region.input.top
  have := region.frame
  refine (read_same (other := startFlag u z) _ _ ?_).trans (read_store _ _ _ _ (by decide))
  intro i lo hi
  rw [loopRAM,statesRAM.outside _ _ _ _ _ _ _ (by omega) (by omega)]
  unfold startRAM startSpills
  split
  · rfl
  rw [store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega),
    store_outside _ _ _ _ _ (by omega)]

private theorem enter (region : Region domain u m work) (small : u 12 ≤ 131072)
    {decoded : Option (ThreeTables × ByteArray)}
    (res : TablesResult domain u m work decoded s (setup u m input base n)) :
    Started domain u work m n (number input)
      ((decoded.bind startStream).map (firstStates (number input))) s := by
  cases decoded with
  | none =>
    obtain ⟨k,r,z,fixed,stable,hit⟩ := res
    exact ⟨k,r,z,fixed,retain stable,hit⟩
  | some pair =>
    obtain ⟨tables,tail⟩ := pair
    obtain ⟨k,r,z,hit,ready⟩ := res
    have pre := ready.startInput region small
    obtain ⟨steps,b,fixed,run,next⟩ := startBits pre hit
    have keep := retain ready.stable
    rw [Option.bind_some,ready.stream]
    split
    · next ok =>
      rw [ok] at run
      obtain ⟨_,p,regs,path⟩ := ready.initial pre ok (next ok) (count := number input) rfl run
      have bounds := firstStates.bounds (number input) tables tail (u := u) (z := z)
        ready.cursor.len ok
      exact ⟨bounds,rfl,Nat.le_trans ready.cursor.bound small,_,p,_,regs,
        ready.initialSlots region ok bounds,installed region r _,keep.loop r _,path⟩
    next bad =>
      have fail : startExit u z = 502 := by
        unfold startExit at bad ⊢
        split at bad
        · exact if_pos (by assumption)
        exact (bad rfl).elim
      rw [fail] at run
      exact ⟨_,_,_,fixed,keep.start r,run⟩

theorem TableCall.resume (call : TableCall u t m (base+width input) n
      (number input) (Sequences.mode input) ZstdPC.block)
    (h : Entry domain u v m input base n) (region : Region domain u m work)
    (lo : u 11 ≤ base) (endPtr : base + input.size = u 11+u 12) (present : width input < input.size)
    (small : u 12 ≤ 131072) {previous : Nat → Option Zstd.Table}
    (prior : ∀ i, i < 3 → Available u work m i (previous i)) (exec : Table.Executes parse)
    (hit : Link.AtPC text domain s fuel ZstdPC.table t (advanced u m input base)) :
    Link.ThroughFills text domain (Started domain u work m n (number input)
      (readInitial (Table.withPrior parse previous) (Sequences.mode input) (suffix input)
        (number input))) s :=
  (call.tables h region lo endPtr present prior exec hit).map fun _ res => enter region small res

theorem TableCall.start (call : TableCall u t m (base+width input) n
      (number input) (Sequences.mode input) ZstdPC.block)
    (h : Entry domain u v m input base n) (region : Region domain u m work)
    (lo : u 11 ≤ base) (endPtr : base + input.size = u 11+u 12) (present : width input < input.size)
    (small : u 12 ≤ 131072) (fresh : readLE m 1 (u 10+36) = 0) (exec : Table.Executes parse)
    (hit : Link.AtPC text domain s fuel ZstdPC.table t (advanced u m input base)) :
    Link.ThroughFills text domain (Started domain u work m n (number input)
      (readInitial parse (Sequences.mode input) (suffix input) (number input))) s :=
  call.resume h region lo endPtr present small (previous := fun _ => none)
    (fun _ _ => .empty fresh) exec hit

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Block.Sequences
