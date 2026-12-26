import InputDecision

/-! The compiler copies hash_blocks first and reads the other four
  fields after the first store. Keep this order explicit. -/
namespace RegScript.RV64.SailProof.Input

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {s : Cpu} {m a : RAM}
  {w u caller : Registers} {pc base start fuel out : Nat} {ok : Bool}

def copied (op : Alu) (w : Registers) (ptr blocks spent left count calls : Nat) :=
  let t := put (put w 10 (op.signed 32 blocks)) 11 ptr
  let t := put (put t 10 (op.signed 32 spent)) 12 (op.signed 32 left)
  let t := put (put t 13 (op.signed 32 count)) 14 (op.signed 32 calls)
  put t 17 (op.plus 0 1)

def CopyCode (code : List Insn) (start : Nat) :=
  ∀ op w, runSegment code op 13 (start+217) w =
    .read 4 (op.plus (w 2) 112) fun blocks =>
    .read 8 (op.plus (w 2) 16) fun ptr =>
    .write 4 (op.plus ptr 16) (op.low (op.signed 32 blocks)) <|
    .read 4 (op.plus (w 2) 96) fun spent =>
    .read 4 (op.plus (w 2) 100) fun left =>
    .read 4 (op.plus (w 2) 104) fun count =>
    .read 4 (op.plus (w 2) 108) fun calls =>
    .write 4 (op.plus ptr 0) (op.low (op.signed 32 spent)) <|
    .write 4 (op.plus ptr 4) (op.low (op.signed 32 left)) <|
    .write 4 (op.plus ptr 8) (op.low (op.signed 32 count)) <|
    .write 4 (op.plus ptr 12) (op.low (op.signed 32 calls)) <|
    .tail (address (start+194)) (copied op w ptr blocks spent left count calls)

def copyResult (m : RAM) (base out : Nat) :=
  let a := storeLE m 4 (out+16) (readLE m 4 (base+112))
  let a := storeLE a 4 out (readLE m 4 (base+96))
  let a := storeLE a 4 (out+4) (readLE m 4 (base+100))
  let a := storeLE a 4 (out+8) (readLE m 4 (base+104))
  storeLE a 4 (out+12) (readLE m 4 (base+108))

theorem copyResult.keep {k : Nat} (away : k < out ∨ out+20 ≤ k) :
    copyResult m base out k = m k := by
  unfold copyResult
  iterate 5 rw [store_outside _ _ _ _ _ (by omega)]

private theorem other (m : RAM) (a p v : Nat) (apart : p+4 ≤ a ∨ a+4 ≤ p) :
    readLE (storeLE m 4 a v) 4 p = readLE m 4 p :=
  read_same _ _ fun k lo hi => store_outside _ _ _ _ _ (by omega)

theorem copyResult.words (m : RAM) (base out : Nat) (i : Nat) (slot : i ∈ [0,4,8,12,16]) :
    readLE (copyResult m base out) 4 (out + i) = readLE m 4 (base+96 + i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at slot
  unfold copyResult
  rcases slot with rfl | rfl | rfl | rfl | rfl
  all_goals
    repeat rw [other _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (read_fits m 4 _)

theorem Fixed.copied (fixed : Fixed base caller w) (ptr blocks spent left count calls : Nat) :
    Fixed base caller (copied rv w ptr blocks spent left count calls) := by
  unfold Input.copied
  iterate 7 refine Fixed.write ?_ _ _ (by decide)
  exact fixed

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.Input
