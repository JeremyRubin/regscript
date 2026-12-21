import RegScript.Nano.Encoding.UlebPacket
import RegScript.Nano.Control.Link
import RegScript.ReleaseControl

namespace RegScript.NanoBase.CallFrame
open Uleb

/-! A CALL consumes a canonical routine id but leaves the bytes after the
id untouched. The 100 input bits comprise the 56-bit uint32 packet, the
saturated directory count, definition flag, and full instruction header. -/

private def field : Layout 56 100 := Layout.slice 0 (by decide)
private def countPin (i : Fin 35) : Fin 100 := ⟨56+i.val,by omega⟩
private def headerPin (i : Fin 8) : Fin 100 := ⟨92+i.val,by omega⟩
private def numberPin (i : Fin 35) : Fin 100 := field.pin (Packet.valuePin i)

def compare (a b : Fin n → Fin m) : (k : Nat) → k ≤ n → Body m
  | 0, _ => .reject
  | k+1, bound =>
    let next := compare a b k (by omega)
    let i : Fin n := ⟨k,by omega⟩
    .branch (a i) (.branch (b i) next .reject) (.branch (b i) .skip next)

theorem compare_eq (a b : Fin n → Fin m) (k : Nat) (bound : k ≤ n) (f : Frame m)
    (x y : Nat) (lhs : ∀ i, f (a i) = x.testBit i.val) (rhs : ∀ i, f (b i) = y.testBit i.val) :
    run (compare a b k bound) f = if x%2^k < y%2^k then some f else none := by
  induction k with
  | zero => simp [compare,run,Nat.mod_one]
  | succ k ih =>
    have low := Nat.mod_lt x (Nat.two_pow_pos k)
    have high := Nat.mod_lt y (Nat.two_pow_pos k)
    have rx := Nat.mod_two_eq_zero_or_one (x/2^k)
    have ry := Nat.mod_two_eq_zero_or_one (y/2^k)
    rw [compare,run]
    simp only [lhs,rhs,run,ih (by omega),Nat.testBit_eq_decide_div_mod_eq]
    rw [Nat.mod_pow_succ (x := x),Nat.mod_pow_succ (x := y)]
    rcases rx with xx|xx <;> rcases ry with yy|yy <;>
      simp [xx,yy] <;> omega

private def matchHeader : List (Fin 8) → Body 100
  | [] => .skip
  | i::is =>
    let next := matchHeader is
    if (176 : UInt8).toBitVec.getLsbD i then .branch (headerPin i) next .reject
    else .branch (headerPin i) .reject next

private theorem matchHeader_eq (is : List (Fin 8)) (f : Frame 100) :
    run (matchHeader is) f =
      if ∀ i ∈ is, f (headerPin i) = (176 : UInt8).toBitVec.getLsbD i then some f else none := by
  induction is with
  | nil => simp [matchHeader,run]
  | cons i is ih =>
    rw [matchHeader]
    cases x : (176 : UInt8).toBitVec.getLsbD i <;> cases y : f (headerPin i) <;>
      simp only [x,y,run,if_true,if_false,Bool.false_eq_true,ih,List.forall_mem_cons,true_and,false_and] <;> simp

def body : Body 100 := .seq (.branch 91 .reject (matchHeader (List.finRange 8)))
  (.seq (field.link Packet.body) (compare numberPin countPin 35 (Nat.le_refl _)))

private def sat (count : Nat) := min count (2^32)
private def env (count : Nat) (mode : Bool) (header : UInt8) : Frame 100 := fun j =>
  if j.val=91 then mode else if 92 ≤ j.val then header.toBitVec.getLsbD (j.val-92)
  else (sat count).testBit (j.val-56)

def inputFrame (count : Nat) (mode : Bool) (header : UInt8) (bs : List UInt8) : Frame 100 :=
  field.put (env count mode header) (Packet.inputFrame bs)

def output (f : Frame 100) := Packet.output (field.get f)

private theorem kept (f : Frame 100) (s : Frame 56) (j : Fin 100) (outside : 56 ≤ j.val) :
    field.put f s j = f j := by simp [field,Layout.slice,Layout.put,show ¬j.val < 56 by omega]

private theorem count_bit (count : Nat) (mode : Bool) (h : UInt8) (s : Frame 56) (i : Fin 35) :
    field.put (env count mode h) s (countPin i) = (sat count).testBit i.val := by
  rw [kept _ _ _ (by simp [countPin])]
  simp [env,countPin,show 56+i.val ≠ 91 by omega,show ¬92 ≤ 56+i.val by omega]

private theorem id_bit (f : Frame 100) (s : Frame 56) (i : Fin 35) :
    field.put f s (numberPin i) = (Packet.output s).1.testBit i.val := by
  change field.get (field.put f s) (Packet.valuePin i) = _
  rw [Layout.get_put]
  exact Packet.valuePin_eq s i

private theorem checkHeader (c : Nat) (mode : Bool) (h : UInt8) (bs : List UInt8) :
    run (matchHeader (List.finRange 8)) (inputFrame c mode h bs) =
      if h=176 then some (inputFrame c mode h bs) else none := by
  rw [matchHeader_eq]
  have pin (i : Fin 8) : inputFrame c mode h bs (headerPin i) = h.toBitVec.getLsbD i.val := by
    unfold inputFrame
    rw [kept _ _ _ (by simp [headerPin]; omega)]
    simp [env,headerPin,show 92+i.val ≠ 91 by omega]
  simp only [pin,List.mem_finRange,forall_const]
  have same : (∀ i : Fin 8, h.toBitVec.getLsbD i.val = (176 : UInt8).toBitVec.getLsbD i.val) ↔ h=176 := by
    constructor
    · exact fun p => UInt8.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq fun i hi => p ⟨i,hi⟩)
    · rintro rfl i; rfl
  simp only [same]

def read (count : Nat) (mode : Bool) (h : UInt8) (bs : List UInt8) : Option ReleaseControl.Frame :=
  (run body (inputFrame count mode h bs)).map fun f =>
    let (id,w) := output f
    .special (.call id) (bs.drop w)

private def packed (count : Nat) (mode : Bool) (h : UInt8) (bs : List UInt8) : Option ReleaseControl.Frame := do
  guard (h=176 ∧ !mode)
  let (id,rest) ← Packet.read bs
  guard (id<count)
  return .special (.call id) rest

@[csimp] theorem read_packed : read = packed := by
  funext count mode h bs
  have modePin : inputFrame count mode h bs 91 = mode := by
    unfold inputFrame
    rw [kept _ _ _ (by decide)]
    simp [env,show (91 : Fin 100).val = 91 by decide]
  unfold read body packed
  simp only [run,modePin,checkHeader,Packet.read_eq]
  cases mode <;> by_cases header : h=176
  all_goals first | simp [header,guard,failure]; done | skip
  subst h
  simp only [Bool.false_eq_true,if_false,if_true,Option.bind_some,guard,Bool.not_false,true_and,pure,bind,if_true]
  unfold inputFrame
  rw [← Layout.link_put]
  have cursor := Packet.source_cursor bs
  cases hv : ReleaseBatch.u32 bs with
  | none =>
    rw [hv] at cursor
    cases hr : run Packet.body (Packet.inputFrame bs) <;> simp_all
  | some p =>
    obtain ⟨id,rest⟩ := p
    have bound : id < 2^32 := by
      unfold ReleaseBatch.u32 at hv
      simp [Option.filter] at hv
      split at hv <;> simp_all
      obtain ⟨good,rfl⟩ := hv
      exact good
    have suffix := ReleaseBatch.u32_suffix hv
    have consumed : bs.drop (bs.length-rest.length) = rest := by
      obtain ⟨pre, rfl⟩ := suffix
      simp
    rw [hv] at cursor
    cases hr : run Packet.body (Packet.inputFrame bs) with
    | none => simp [hr] at cursor
    | some s =>
      have eq : Packet.output s = (id,bs.length-rest.length) := by simpa [hr] using cursor
      simp only [Option.map_some,Option.bind_some]
      rw [compare_eq _ _ _ _ _ _ _ (id_bit _ s) (count_bit count false 176 s)]
      rw [eq]
      have a : id < 2^35 := by omega
      have b : sat count < 2^35 := by unfold sat; omega
      have small : id < sat count ↔ id < count := by unfold sat; omega
      by_cases ok : id<count
      all_goals simp [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,small,ok,output,Layout.get_put,eq,consumed,failure]

theorem read_operands (count : Nat) (mode : Bool) (h : UInt8) (bs : List UInt8) :
    read count mode h bs = (do
      guard (h=176 ∧ !mode)
      let (id,rest) ← ReleaseBatch.u32 bs
      guard (id<count)
      return .special (.call id) rest) := by
  simp only [read_packed,packed,Packet.read_eq]

theorem read_eq (d : ReleaseControl.Directory) (mode : Bool) (loops : Nat) (h : UInt8) (bs : List UInt8)
    (family : h.toNat/16=11) :
    read d.routines.length mode h bs = ReleaseControl.frame d mode loops h (63::bs) := by
  have proper : h.toNat % 16 = 0 ↔ h = 176 := by rw [← UInt8.toNat_inj]; change _ ↔ h.toNat=176; omega
  simp [read_packed,packed,Packet.read_eq,ReleaseControl.frame,family,proper]

#guard (run body (inputFrame 129 false 176 [128,1,255])).map output == some (128,2)
#guard (run body (inputFrame 128 false 176 [128,1])).isNone
#guard (run body (inputFrame 4294967297 false 176 [255,255,255,255,15])).map output == some (4294967295,5)
#guard (run body (inputFrame 1 true 176 [0])).isNone
#guard (run body (inputFrame 1 false 177 [0])).isNone

end RegScript.NanoBase.CallFrame
