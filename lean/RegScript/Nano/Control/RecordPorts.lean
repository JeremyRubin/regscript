import RegScript.Nano.Control.LocalRecord

namespace RegScript.NanoBase.RecordPorts
open UlebSelect ReleaseControl ProgramTokens PolicyShape

abbrev inputs (n : Nat) := BatchRecord.raw n+(35+2)
def bits (n : Nat) := n.log2+3
abbrev row (n : Nat) := 4*bits n
abbrev width (n : Nat) := inputs n + (BatchSchedule.width n n + row n)
def src (n : Nat) := Product.left (inputs n) (BatchSchedule.width n n + row n)
def result (n : Nat) : Layout (row n) (width n) := Layout.slice (inputs n+BatchSchedule.width n n) (by unfold width; omega)

def data (d : Directory) (mode : Bool) (bs : Bytes) : Frame (inputs bs.length) :=
  Product.pack (BatchRecord.data d.routines.length (BatchRecord.clampWord d.banks.length 256 (by decide))
    (BatchRecord.clampWord (520000-d.bankBytes) 1020 (by decide)) bs)
    (Product.pack (fun i => (min d.routines.length (2^32)).testBit i.val) (fun i => if i=0 then mode else false))

def input (d : Directory) (mode : Bool) (bs : Bytes) := Product.pack (data d mode bs) (fun _ : Fin (BatchSchedule.width bs.length bs.length+row bs.length) => false)

private def ports (n pc : Nat) : LocalRecord.Ports (inputs n) where
  bytes j i := (Product.left _ 37).pin ((BatchRecord.ports n).bytes (pc+j) i)
  mode := (Product.right (BatchRecord.raw n) _).pin ((Product.right 35 2).pin 0)
  zero := (Product.right (BatchRecord.raw n) _).pin ((Product.right 35 2).pin 1)
  routines i := (Product.right (BatchRecord.raw n) _).pin ((Product.left 35 2).pin i)
  banks i := (Product.left _ 37).pin ((BatchRecord.ports n).banks i)
  free i := (Product.left _ 37).pin ((BatchRecord.ports n).free i)

private def temp (n cap : Nat) (bounded : cap≤n) : BatchContext.Scratch cap (width n) := fun a s ha hs =>
  .slice (inputs n) (by
    change inputs n+(((a+1)*8+(s+1)*8+8)+((s+1+8)+s*8)) ≤
      inputs n+((((n+1)*8+(n+1)*8+8)+((n+1+8)+n*8))+row n); omega)

private def choose (n : Nat) (g : Nat → Body (width n)) : List (Fin (n+1)) → Body (width n)
  | [] => .reject
  | i::is => .branch ((src n).pin ((Product.left _ 37).pin (BatchRecord.oneHot n i))) (g i.val) (choose n g is)

private def liveCount (n cap : Nat) (g : Nat → Body (width n)) :=
  choose n g ((List.finRange (n+1)).filter (fun i => i.val≤cap))

private theorem choose_eq (d : Directory) (mode : Bool) (bs : Bytes) (g : Nat → Body (width bs.length))
    (xs : List (Fin (bs.length+1))) :
    run (choose bs.length g xs) (input d mode bs) =
      if d.routines.length ∈ xs.map Fin.val then run (g d.routines.length) (input d mode bs) else none := by
  induction xs with
  | nil => simp [choose,run]
  | cons i xs ih =>
    have bit : input d mode bs ((src _).pin ((Product.left _ 37).pin (BatchRecord.oneHot _ i))) = decide (i.val=d.routines.length) := by
      simp [input,src,data,BatchRecord.data_count]
    by_cases eqn : i.val=d.routines.length
    · simp [choose,run,bit,eqn]
    · simp [choose,run,bit,eqn,Ne.symm eqn,ih]

private theorem count_eq (d : Directory) (mode : Bool) (bs : Bytes) (cap : Nat) (room : cap≤bs.length) (g : Nat → Body (width bs.length)) :
    run (liveCount bs.length cap g) (input d mode bs) =
      if d.routines.length≤cap then run (g d.routines.length) (input d mode bs) else none := by
  rw [liveCount,choose_eq]
  have mem : d.routines.length ∈ ((List.finRange (bs.length+1)).filter (fun i => i.val≤cap)).map Fin.val ↔ d.routines.length≤cap := by
    simp only [List.mem_map,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,Fin.exists_iff]
    constructor
    · rintro ⟨i,hi,le,rfl⟩; exact le
    · intro h; exact ⟨_,by omega,h,rfl⟩
  simp only [mem]

def field : Option Shape → Fin 4 → Nat
  | none,_ => 0
  | some .marker,r => if r=0 then 1 else 0
  | some (.atom w),r => if r=0 then 2 else if r=1 then w else 0
  | some (.loop s),r => if r=0 then 3 else if r=1 then s else 0
  | some (.branch h y no),r => if r=0 then 4 else if r=1 then h else if r=2 then y else no

def encode (n : Nat) (s : Option Shape) : Frame (row n) := Compile.pack fun r i => (field s r).testBit i.val

private def emit (n : Nat) (s : Shape) : Body (width n) := (result n).link (Product.constant (encode n (some s)))

/-- Directory and program inputs stay live for every speculative
coordinate. Only its bound and nesting level enter the circuit. -/
def body (n pc len loops : Nat) : Body (width n) :=
  let l := min len (n-pc)
  LocalRecord.body (ports n pc) (src n) l loops (liveCount n (l-2)) (temp n (l-2) (by dsimp [l]; omega)) (emit n)

private theorem length_eq (n pc loops a b : Nat) (ha : a-2≤n) (hb : b-2≤n) (same : a=b) :
    LocalRecord.body (ports n pc) (src n) a loops (liveCount n (a-2)) (temp n (a-2) ha) (emit n) =
    LocalRecord.body (ports n pc) (src n) b loops (liveCount n (b-2)) (temp n (b-2) hb) (emit n) := by
  subst b; rfl

def output (n : Nat) := (result n).get

theorem body_eq (d : Directory) (mode : Bool) (bs : Bytes) (pc len loops : Nat) :
    (run (body bs.length pc len loops) (input d mode bs)).map (output bs.length) =
      (LocalRecord.geometry (source d mode bs pc len loops)).map (fun g => encode bs.length (some g)) := by
  let n := bs.length
  let wire := (bs.drop pc).take len
  let cap := wire.length-2
  have room : cap≤n := by simp [cap,wire,n]; omega
  let bank := BatchRecord.clampWord d.banks.length 256 (by decide)
  let free := BatchRecord.clampWord (520000-d.bankBytes) 1020 (by decide)
  have raw := BatchRecord.data_bytes d.routines.length bank free bs
  have enc : Encoded (ports n pc).bytes ((src n).get (input d mode bs)) wire := by
    intro j hj i
    simp only [ports,input,src,Product.left_get,data,wire,n,Product.pack_left,List.getElem_take,List.getElem_drop]
    have bound : pc+j < bs.length := by simp [wire] at hj; omega
    exact raw (pc+j) bound i
  have bounds := BatchRecord.data_bounds d.routines.length bank free bs
  have go := LocalRecord.body_eq (ports n pc) (src n) bs pc len loops d mode (input d mode bs) bank free
    (liveCount n cap) (temp n cap room) (emit n) enc
    (by simp [ports,input,src,data,n]) (by simp [ports,input,src,data,n]) (by simp [ports,input,src,data,n])
    (fun i => by simpa [ports,input,src,data,n] using (bounds i).1)
    (fun i => by simpa [ports,input,src,data,n] using (bounds i).2)
    (BatchRecord.limits_eq _ _ _) (count_eq _ _ _ _ room)
    (fun a s ha hs i => by simp [temp,src,Product.left,Layout.slice,Nat.not_le_of_gt i.isLt])
    (fun a s ha hs => by
      funext i
      simp [temp,input,Layout.get,Layout.slice,Product.pack,show ¬inputs n+i.val<inputs n by omega,n])
  have eval : run (body n pc len loops) (input d mode bs) = (LocalRecord.geometry (source d mode bs pc len loops)).bind (fun t => run (emit n t) (input d mode bs)) := by
    unfold body
    rw [length_eq n pc loops (min len (n-pc)) wire.length _ room (by simp [wire,n])]
    exact go
  rw [eval]
  cases g : LocalRecord.geometry (source d mode bs pc len loops) with
  | none => rfl
  | some sh => simp [emit,output,Layout.link_eq,n]

end RegScript.NanoBase.RecordPorts
