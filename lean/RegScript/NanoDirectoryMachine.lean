import RegScript.NanoDirectoryFile
import RegScript.NanoDirectoryBank

namespace RegScript.NanoBase.DirectoryMachine
open Std.Tactic.BVDecide

/-- The first nine words are the input length, byte cursor, bank count,
arena end, two temporary ULEBs, routine count, main size and directory cost.
Bank entries hold offset/capacity/width/stride; routine entries hold start/size. -/
abbrev rows := 9+4*64+2*255
abbrev Row := Fin rows
def live : Row := 0
def position : Row := 1
def banks : Row := 2
def arena : Row := 3
private def code : Row := 4
private def slots : Row := 5
def routines : Row := 6
def mainSize : Row := 7
def charge : Row := 8
def bankRow (r : Fin 64) (field : Fin 4) : Row :=
  ⟨9+4*r.val+field.val,by have := r.isLt; have := field.isLt; unfold rows; omega⟩
def routineRow (r : Fin 255) (field : Fin 2) : Row :=
  ⟨9+4*64+2*r.val+field.val,by have := r.isLt; have := field.isLt; unfold rows; omega⟩

private def memory (cap : Nat) := 8*cap+32*rows
private def base (cap : Nat) := memory cap+57
private def data (cap : Nat) : Layout (8*cap) (base cap) := .slice 0 (by unfold base memory; omega)
private def register (cap : Nat) (r : Row) : Layout 32 (base cap) :=
  .slice (8*cap+32*r.val) (by have := r.isLt; unfold base memory; omega)
private def packet (cap : Nat) : Layout 56 (base cap) := .slice (memory cap) (by unfold base; omega)
private def zero (cap : Nat) : Fin (base cap) := ⟨memory cap+56,by unfold base; omega⟩

private theorem outside {m n a b w : Nat} (lhs : a+m ≤ w) (rhs : b+n ≤ w)
    (away : a+m≤b ∨ b+n≤a) (i : Fin n) :
    (Layout.slice a lhs).localPin ((Layout.slice b rhs).pin i) = none := by
  have := i.isLt
  simp [Layout.slice]; omega

def reader (cap : Nat) : DirectoryRead.Ports cap (base cap) where
  reader := ⟨data cap,packet cap,fun i => outside _ _ (Or.inr (by unfold memory; omega)) i⟩
  position := (register cap position).pin
  limit := (register cap live).pin
  zero := zero cap
  keepsPos i := outside (by unfold base; omega) _ (Or.inr (by have := position.isLt; unfold memory; omega)) i
  keepsLimit i := outside (by unfold base; omega) _ (Or.inr (by have := live.isLt; unfold memory; omega)) i
  keepsZero := by simp [packet,zero,Layout.slice]

private def arg (offset : Nat) : BVExpr 32 := .extract offset 32 (.var (w:=96) 0)
private def placeBank := DirectoryBank.encode (DirectoryBank.stage (arg 0) (arg 32) (arg 64))
private def diff := BVExpr.bin (arg 0) .add (.bin (.un .not (arg 32)) .add (.const 1))
private def add := BVExpr.bin (arg 0) .add (arg 32)
private def work := max (max (Circuit.wordProgram placeBank).size (Circuit.wordProgram DirectoryAdvance.expression).size)
  (max (Circuit.wordProgram diff).size (Circuit.wordProgram add).size)
def size (cap : Nat) := DirectoryRead.size (base cap)+work+193
private def host (cap : Nat) : Layout (DirectoryRead.size (base cap)) (size cap) :=
  .slice 0 (by unfold size; omega)
private def args (cap : Nat) : Layout (base cap) (size cap) := .slice 0 (by unfold size DirectoryRead.size; omega)
private def scratch (cap : Nat) (k : Nat) (h : k≤work) : Layout k (size cap) :=
  .slice (DirectoryRead.size (base cap)) (by unfold size; omega)
private def out (cap : Nat) (w : Nat) (h : w≤193) : Layout w (size cap) :=
  .slice (DirectoryRead.size (base cap)+work) (by unfold size; omega)

def words (cap : Nat) (r : Row) : Layout 32 (size cap) :=
  .slice (8*cap+32*r.val) (by have := r.isLt; unfold size base DirectoryRead.size memory; omega)
def bytes (cap : Nat) : Layout (8*cap) (size cap) :=
  .slice 0 (by unfold size DirectoryRead.size base memory; omega)
private def zeroPin (cap : Nat) := (args cap).pin (zero cap)

private def field (cap : Nat) (dst : Row) : Body (size cap) :=
  .seq ((host cap).link (DirectoryRead.body (reader cap)))
    (.seq (DirectoryFile.copy (words cap dst) (fun i => (host cap).pin (DirectoryRead.numberPin (reader cap) i)))
      (DirectoryFile.copy (words cap position) (fun i => (host cap).pin
        ((DirectoryRead.cursor (base cap)).pin ⟨i.val,by have := i.isLt; omega⟩))))

private def pins (cap : Nat) (r s t : Row) (i : Fin 96) : Fin (base cap) :=
  if h : i.val<32 then (register cap r).pin ⟨i.val,h⟩
  else if h : i.val<64 then (register cap s).pin ⟨i.val-32,by omega⟩
  else (register cap t).pin ⟨i.val-64,by have := i.isLt; omega⟩

private def word (cap : Nat) (e : BVExpr w) (wOK : w≤193) (room : (Circuit.wordProgram e).size≤work)
    (r s t : Row) := PinnedWord.body (pins cap r s t) e (args cap) (scratch cap _ room) (out cap w wOK)

private def save (cap : Nat) (dst : Row) (offset : Nat) (h : offset+32≤193) :=
  DirectoryFile.copy (words cap dst) fun i => (out cap 193 (by decide)).pin
    ⟨offset+i.val,by have := i.isLt; omega⟩

private def steps (xs : List (Body n)) := xs.foldr Body.seq .skip
private def valid (cap : Nat) (offset : Fin 193) : Body (size cap) :=
  .branch ((out cap 193 (by decide)).pin offset) .skip .reject
private def bank (cap : Nat) (i : Fin 64) := steps [
  field cap code,field cap slots,
  word cap placeBank (by decide) (by unfold work; omega) arena code slots, valid cap 192,
  save cap (bankRow i 0) 96 (by decide),save cap (bankRow i 1) 64 (by decide),
  save cap (bankRow i 2) 32 (by decide),save cap (bankRow i 3) 0 (by decide),save cap arena 128 (by decide)]

private def nonzero (pins : List (Fin n)) : Body n := pins.foldr (fun i k => .branch i .skip k) .reject
private def length (cap : Nat) (i : Fin 255) : Body (size cap) := .seq (field cap (routineRow i 1))
  (nonzero ((List.finRange 32).map (words cap (routineRow i 1)).pin))

private def span_ (cap : Nat) (i : Fin 255) := steps [
  DirectoryFile.copy (words cap (routineRow i 0)) (words cap position).pin,
  word cap DirectoryAdvance.expression (by decide) (by unfold work; omega) position (routineRow i 1) live,
  valid cap 32,save cap position 0 (by decide)]

/-- Only one copy of each per-slot body is generated. The count
comparison is a most-significant-bit-first branch over a 32-bit word. -/
private def greater (pins : List (Fin 32)) (source : Fin 32 → Fin n) (k : Nat) (yes no : Body n) : Body n :=
  pins.foldr (fun i rest => if k.testBit i.val then .branch (source i) rest no else .branch (source i) yes rest) no

private def table (cap : Nat) (r : Row) (limit : Nat) (entry : Fin limit → Body (size cap)) : Body (size cap) :=
  let gt := greater (List.finRange 32).reverse (words cap r).pin
  .seq (gt limit .reject .skip) (steps ((List.finRange limit).map fun i => gt i.val (entry i) .skip))

private def clear (cap : Nat) (r : Row) : Body (size cap) :=
  steps ((List.finRange 32).map fun i => .literal ((words cap r).pin i) false)

/-- Run after the authenticated header. The caller provides the selected
bytes, their live length, the first directory offset and the bank count. -/
def body (cap : Nat) : Body (size cap) :=
  let bankLimit := min (cap/2) 64
  let routineLimit := min cap 255
  steps [
  .literal (zeroPin cap) false, clear cap arena,
  table cap banks bankLimit (fun i => bank cap (i.castLE (Nat.min_le_right ..))), field cap routines,
  table cap routines routineLimit (fun i => length cap (i.castLE (Nat.min_le_right ..))),
  table cap routines routineLimit (fun i => span_ cap (i.castLE (Nat.min_le_right ..))),
  word cap diff (by decide) (by unfold work; omega) live position live,save cap mainSize 0 (by decide),
  word cap add (by decide) (by unfold work; omega) banks routines live,save cap charge 0 (by decide)]

end RegScript.NanoBase.DirectoryMachine
