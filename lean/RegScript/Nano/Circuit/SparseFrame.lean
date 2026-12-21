import RegScript.Nano.Storage.PinStore
import RegScript.BoundedFold
import Std.Data.HashMap.Lemmas

namespace RegScript.NanoBase.SparseFrame

/-- The input can span very large public regions. Store just the gates
that have written a bit, retaining the original frame for other reads. -/
private structure Writes where
  bits : Std.HashMap Nat Bool
  low : Nat
  high : Nat
  bounds : ∀ k ∈ bits, low ≤ k ∧ k ≤ high

private def empty (width : Nat) : Writes := ⟨∅, width, 0, by simp⟩

private def Writes.insert (w : Writes) (k : Nat) (v : Bool) : Writes where
  bits := w.bits.insert k v
  low := min w.low k
  high := max w.high k
  bounds j mem := by
    rw [Std.HashMap.mem_insert] at mem
    rcases mem with eq | prev
    · have : k = j := by simpa using eq
      omega
    · have := w.bounds j prev
      omega

private def read (input : Frame n) (written : Writes) (pin : Fin n) :=
  match written.bits[pin.val]? with
  | some bit => bit
  | none => input pin

private theorem write_read (input : Frame n) (written : Writes) (pin : Fin n) (bit : Bool) :
    read input (written.insert pin.val bit) = fun i => if i=pin then bit else read input written i := by
  funext i
  by_cases h : i=pin
  · subst i
    simp [read, Writes.insert]
  · have diff : pin.val ≠ i.val := fun eq => h (Fin.ext eq.symm)
    simp [read, Writes.insert, Std.HashMap.getElem?_insert, diff, h]

private def execute (input : Frame n) (code : Body n) (written : Writes) : Option Writes :=
  match code with
  | .skip => some written
  | .reject => none
  | .literal dst bit => some (written.insert dst.val bit)
  | .nand dst a b => some (written.insert dst.val (!(read input written a && read input written b)))
  | .seq a b => (execute input a written).bind (execute input b)
  | .branch i yes no => if read input written i then execute input yes written else execute input no written
  | .repeatN count body => count.foldM (fun _ _ w => execute input body w) written

private theorem execute_eq (input : Frame n) (code : Body n) (w : Writes) :
    (execute input code w).map (read input) = run code (read input w) := by
  induction code generalizing w with
  | skip | reject => rfl
  | literal dst value => exact congrArg some (write_read ..)
  | nand dst a b => exact congrArg some (write_read ..)
  | seq a b ha hb =>
    rw [execute, run, ←ha]
    cases execute input a w with
    | none => rfl
    | some next => exact hb next
  | branch i yes no hy hn => cases h : read input w i <;> simp [execute,run,h,hy,hn]
  | repeatN count body ih => exact foldM_map (read input) _ _ ih count w

/-- Most reads of a completed gate frame belong to other workspaces. -/
private def overlay (input : Frame n) (w : Writes) : Frame n := fun pin =>
  if w.low ≤ pin.val ∧ pin.val ≤ w.high then read input w pin else input pin

private theorem overlay_eq (input : Frame n) (w : Writes) : overlay input w = read input w := by
  funext i
  unfold overlay
  split
  · rfl
  · rename_i miss
    have absent : i.val ∉ w.bits := fun mem => miss (w.bounds _ mem)
    simp [read, Std.HashMap.getElem?_eq_none absent]

def evaluate (code : Body n) (input : Frame n) : Option (Frame n) :=
  (execute input code (empty n)).map (overlay input)

@[csimp] theorem run_sparse : @run = @evaluate := by
  funext n code input
  have initial : read input (empty n) = input := by funext i; simp [read, empty]
  rw [evaluate, show overlay input = read input from funext (overlay_eq input), execute_eq, initial]

private def installBits (s : PinStore n) : List (Nat × Bool) → PinStore n
  | [] => s
  | (k,v)::tail =>
    let next := if h : k<n then s.writeBit ⟨k,h⟩ v else s
    installBits next tail

private theorem installBits_eq (w : Writes) (s : PinStore n) (input : Frame n) (keys : List (Nat × Bool)) (i : Fin n)
    (valid : ∀ p∈keys, w.bits[p.1]?=some p.2)
    (outside : (∀ b, (i.val,b) ∉ keys) → s.read i=read input w i) :
    (installBits s keys).read i=read input w i := by
  induction keys generalizing s with
  | nil => exact outside (by simp)
  | cons pair tail ih =>
    obtain ⟨k,v⟩ := pair
    apply ih _ (fun p hp => valid p (List.mem_cons_of_mem _ hp))
    intro miss
    by_cases same : k=i.val
    · subst k
      simp [i.isLt,PinStore.writeBit_eq,read,valid _ List.mem_cons_self]
    · have kept := outside (by intro b; simp [Ne.symm same,miss])
      split
      · rw [PinStore.writeBit_eq];simpa [Fin.ext_iff,Ne.symm same] using kept
      · exact kept

private theorem dense_mem (w : Writes) (dense : w.high+1-w.low ≤ w.bits.size) (k : Nat)
    (inside : w.low ≤ k ∧ k < w.low+(w.high+1-w.low)) : k ∈ w.bits := by
  apply Classical.byContradiction
  intro miss
  have distinct : (k::w.bits.keys).Nodup := List.nodup_cons.mpr ⟨by simpa using miss,Std.HashMap.nodup_keys⟩
  have subset : k::w.bits.keys ⊆ List.range' w.low (w.high+1-w.low) := by
    intro j hj
    rw [List.mem_range'_1]
    rcases List.mem_cons.mp hj with rfl | member
    · exact inside
    · have := w.bounds _ (Std.HashMap.mem_keys.mp member)
      omega
  have size := distinct.length_le_of_subset subset
  simp only [List.length_cons,Std.HashMap.length_keys,List.length_range'] at size
  omega

private def flush (s : PinStore n) (w : Writes) : PinStore n :=
  if w.high+1-w.low ≤ w.bits.size then
    s.writeRange w.low (w.high+1-w.low) (fun i => w.bits[i.val]?.getD false)
  else installBits s w.bits.toList

private theorem flush_eq (s : PinStore n) (w : Writes) : (flush s w).read=read s.read w := by
  funext i
  unfold flush
  split
  · rename_i dense
    rw [PinStore.writeRange_eq]
    split
    · rename_i inside
      have mem := dense_mem w dense i.val inside
      simp [read,Std.HashMap.getElem?_eq_some_getElem mem]
    · rename_i no
      have miss : i.val ∉ w.bits := by
        intro mem
        have := w.bounds _ mem
        omega
      simp [read,Std.HashMap.getElem?_eq_none miss]
  · apply installBits_eq _ _ _ _ _ (fun p hp => Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hp)
    intro miss
    cases loc : w.bits[i.val]? with
    | none => simp [read,loc]
    | some b => exact False.elim (miss b (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr loc))

/-- An action may rewrite the same scratch bit many times. Execute its
gates against one sparse map and publish the final writes together. -/
def storeRun (code : Body n) (s : PinStore n) :=
  match code with
  | .skip => some s
  | .reject => none
  | _ => (execute s.read code (empty n)).map (flush s)

theorem storeRun_eq (code : Body n) (s : PinStore n) :
    (storeRun code s).map PinStore.read=NanoBase.run code s.read := by
  have initial : read s.read (empty n) = s.read := by funext i; simp [read,empty]
  cases code <;> first | rfl | rw [storeRun,Option.map_map,
    show PinStore.read ∘ flush s = read s.read from funext (flush_eq s),execute_eq,initial] <;> simp

end RegScript.NanoBase.SparseFrame
