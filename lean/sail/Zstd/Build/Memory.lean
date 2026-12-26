import Zstd.Build.RowState

/-! A row changes one counter and three bytes of its own record.
    The symbol in byte two survives, as do all other rows. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Zstd.BuildFse

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Entries (w : Registers) (m : RAM) (out : Array Zstd.Entry) :=
  ∀ i e, out[i]? = some e →
    readLE m 2 (w 10 + 4 * i) = e.base ∧ readLE m 1 (sym w i) = e.symbol ∧
    readLE m 1 (w 10 + 4 * i + 3) = e.bits

variable {domain : Nat → Prop} {w : Registers} {log i x state : Nat} {freq : List Int}
  {m : RAM} {next : Array Nat} {out : Array Zstd.Entry}

private theorem preserves {j : Nat}
    (away : j < counters w + 2 * x ∨ counters w + 2 * x + 2 ≤ j)
    (base : j < w 10 + 4 * i ∨ w 10 + 4 * i + 2 ≤ j)
    (bits : j ≠ w 10 + 4 * i + 3) :
    rowMemory w m log i x state j = m j := by
  rw [rowMemory,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ base,
    store_outside _ _ _ _ _ away]

theorem Frame.rowOutside (h : Frame domain w log freq) (inside : i < 2^log)
    (idx : x < freq.length) : Outside w log m (rowMemory w m log i x state) := by
  have := h.stackTop
  have := h.valid.cap
  intro j a b
  apply preserves <;> first | omega | unfold counters; omega

theorem Frame.rowSymbols (h : Frame domain w log freq) {symbols : List Nat}
    (endPos : i + 1 + symbols.length = 2^log) (idx : x < freq.length)
    (data : Symbols w m (i+1) symbols) :
    Symbols w (rowMemory w m log i x state) (i+1) symbols := by
  have := h.stackTop
  have := h.valid.cap
  have := h.tableStack
  intro j y eq
  have := (List.getElem?_eq_some_iff.mp eq).choose
  refine (read_same _ _ ?_).trans (data j y eq)
  intro k lo hi
  unfold sym at lo hi
  apply preserves
  · unfold counters; omega
  · omega
  omega

theorem Frame.rowCounters (h : Frame domain w log freq)
    (inside : i < 2^log) (size : next.size = freq.length)
    (found : next[x]? = some state) (bound : state < 2 * 2^log)
    (data : Counters w m next) :
    Counters w (rowMemory w m log i x state) (next.setIfInBounds x (state+1)) := by
  have idx := (Array.getElem?_eq_some_iff.mp found).choose
  have := h.valid.cap
  have := h.stackTop
  have := h.tableStack
  have := h.limit
  intro j y eq
  have len := (Array.getElem?_eq_some_iff.mp eq).choose
  simp only [Array.size_setIfInBounds] at len
  by_cases same : x = j
  · subst j
    simp [idx] at eq
    subst y
    refine (read_same _ _ ?_).trans (read_store m 2 (counters w + 2 * x) (state+1) (by omega))
    intro k lo hi
    unfold counters at lo hi
    rw [rowMemory,store_outside _ _ _ _ _ (by omega),store_outside _ _ _ _ _ (by omega)]
  have read : next[j]? = some y := by simpa [same] using eq
  refine (read_same _ _ ?_).trans (data _ _ read)
  intro k lo hi
  unfold counters at lo hi
  apply preserves
  · unfold counters; omega
  · omega
  omega

theorem Frame.rowEntries (h : Frame domain w log freq)
    (inside : i < 2^log) (idx : x < freq.length) (size : out.size = i)
    (symbol : readLE m 1 (sym w i) = x) (data : Entries w m out)
    (pos : 0 < state) (bound : state < 2 * 2^log) :
    let bits := log - state.log2
    Entries w (rowMemory w m log i x state)
      (out.push ⟨state * 2^bits - 2^log,x,bits⟩) := by
  have := h.valid.cap
  have := h.valid.hi
  have := h.stackTop
  have := h.tableStack
  have := h.limit
  intro bits j e read
  have len := (Array.getElem?_eq_some_iff.mp read).choose
  rw [Array.size_push,size] at len
  rw [Array.getElem?_push,size] at read
  by_cases old : j < i
  · rw [if_neg (by omega)] at read
    have same (k : Nat) (lo : w 10 ≤ k) (hi : k < w 10 + 4 * i) :
        rowMemory w m log i x state k = m k := by
      apply preserves
      · unfold counters; omega
      · omega
      omega
    obtain ⟨base,symb,width⟩ := data _ _ read
    exact ⟨(read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans base,
      (read_same _ _ (fun k lo hi => same k (by unfold sym at lo; omega)
        (by unfold sym at hi; omega))).trans symb,
      (read_same _ _ (fun k lo hi => same k (by omega) (by omega))).trans width⟩
  have atEnd : j = i := by omega
  subst j
  simp at read
  subst e
  have small : bits ≤ log := Nat.sub_le _ _
  have product := (scaled pos bound).2.2
  rw [Nat.shiftLeft_eq] at product
  change state * 2^bits < _ at product
  refine ⟨?_,?_,read_store _ _ _ _ (by change bits < 256; omega)⟩
  · unfold rowMemory
    dsimp only
    refine (read_same _ _ ?_).trans (read_store (storeLE m 2 (counters w + 2 * x) (state+1))
      2 _ _ (by change state * 2^bits - 2^log < 256^2; omega))
    intro k lo hi
    apply store_outside
    omega
  refine (read_same _ _ ?_).trans symbol
  intro k lo hi
  unfold sym at lo hi
  apply preserves
  · unfold counters; omega
  · omega
  omega

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
