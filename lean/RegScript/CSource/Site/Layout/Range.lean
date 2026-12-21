import RegScript.CSource.Site.Layout.Events

namespace RegScript.CSource.ReleaseLayout
open Native ReleaseControl ReleaseSite
local instance : NatCast UInt64 := ⟨UInt64.ofNat⟩

structure Borrow (cells : Fin 4 → Option UInt8) (value : Nat → UInt8) (base : Nat) (active : List Nat) : Prop where
  values : Layout.Slots (fun i => (value i).toNat) base active
  cellsOk : ∀ i n (j : Fin 4), active[i]? = some n → j.val = base+i → cells j = some (value j.val)

theorem Borrow.tail {cells value base active} (b : Borrow cells value base active) :
    Borrow cells value (base+1) active.tail := by
  refine ⟨b.values.tail,?_⟩
  intro i n j hit ix
  cases active with
  | nil => simp at hit
  | cons a rest =>
    exact b.cellsOk (i+1) n j (by simpa using hit) (by omega)

private theorem atom_layout (pc target : Nat) (a : Atom) (active : List Nat) :
    VM.instrLayout target active (layoutInstr (.atom pc a)) = ⟨1,if pc=target then some 0 else none⟩ := by
  cases a <;> rfl

/-- A certified main interval realizes the physical do/while path from its
entry to its boundary. Only the target-containing child borrows an ordinal.
All partial widths and selections advance the native words modulo 2^64. -/
theorem rangeTrace {d : Directory} {depth pc bytes code} (shape : Shape d depth pc bytes code)
    (wire : Bytes) (target : UInt32) (cells : Fin 4 → Option UInt8) (value : Nat → UInt8)
    (hi : Nat) (fs : List Scan.Saved) (valid : pc ≤ hi) (bounded : hi ≤ wire.length)
    (view : rangeBytes wire pc hi = bytes) (loops : Scan.loops fs = depth.loops)
    (ifs : Scan.ifs fs = depth.branches) (active : List Nat) (borrow : Borrow cells value depth.loops active)
    (zone : Region target.toNat pc bytes active code) (c : Layout.Counters)
    (rs : List (Layout.Repeat UInt64)) :
    ∃ after, Trace d wire target cells value ⟨pc,hi,fs⟩ ⟨Layout.wordCounts c,rs⟩
        ⟨hi,hi,fs⟩ ⟨Layout.wordCounts after,rs⟩ ∧
      Layout.Tracks target.toNat pc hi (VM.codeLayout target.toNat active (layoutCode code)) c after := by
  induction shape generalizing hi fs active c rs with
  | nil depth pc =>
    have len := congrArg List.length view
    simp [rangeBytes,Nat.min_eq_left (show hi-pc ≤ wire.length-pc by omega)] at len
    have same : pc = hi := by omega
    subst hi
    exact ⟨_,.done ..,Layout.empty ..⟩
  | @op depth pc h tail a args rest xs read suffix ih =>
    have part := op_span read
    have leaves := rangeBytes_split wire pc hi (h::args) rest valid bounded (by simpa [part] using view)
    have width : pc+(h::args).length = pc+1+args.length := by simp; omega
    rw [width] at leaves
    have live : pc ≠ hi := by omega
    have nextZone := opRegion read zone
    obtain ⟨after,path,mark⟩ := ih hi fs leaves.2.2 bounded leaves.2.1 loops ifs active borrow nextZone
      (Layout.header target.toNat pc false c) rs
    have head := opTrace (target := target) (ord := cells) (value := value) fs c rs live view (loops ▸ read)
    refine ⟨after,head.append path,?_⟩
    simp only [layoutCode,VM.codeLayout,atom_layout]
    exact Layout.append (by omega) leaves.2.2 (Layout.ordinary _ _ _ _ (by omega)) mark
  | @branch depth pc h tail cond n yes no rest ys ns xs read room left right suffix il ir is =>
    obtain ⟨pre,sz,part⟩ := item_parts read
    obtain ⟨_,rem,sh⟩ := rangeBytes_split wire pc hi (h::pre) (yes++(no++rest)) valid bounded
      (by simpa [part] using view)
    have plen : (h::pre).length = n := by simp; omega
    rw [plen] at rem sh
    obtain ⟨leftSlice,rem,lh⟩ := rangeBytes_split _ _ _ _ _ sh bounded rem
    obtain ⟨rightSlice,restSlice,rh⟩ := rangeBytes_split _ _ _ _ _ lh bounded rem
    obtain ⟨ly,ln,lr⟩ := branchRegions read left right suffix zone
    let start := pc+n
    let split := start+yes.length
    let stop := split+no.length
    let pushed := Scan.Saved.mk false stop hi :: fs
    have pos : pc < start := by dsimp [start]; omega
    have room' : Scan.ifs fs < 32 := ifs ▸ room
    have lp : Scan.loops pushed = depth.loops := by simpa [pushed,Scan.loops] using loops
    have ip : Scan.ifs pushed = depth.branches+1 := by simp [pushed,Scan.ifs] at *; omega
    obtain ⟨cy,py,ty⟩ := il split pushed (by dsimp [split]; omega) (Nat.le_trans lh bounded)
      leftSlice lp ip active borrow ly (Layout.header target.toNat pc false c) rs
    obtain ⟨cn,pn,tn⟩ := ir stop pushed (by dsimp [stop]; omega) (Nat.le_trans rh bounded)
      rightSlice lp ip active borrow ln cy rs
    obtain ⟨cz,pz,tz⟩ := is hi fs rh bounded restSlice loops ifs active borrow lr cn rs
    have entered := branchEnter (target := target) (ord := cells) (value := value) fs c rs
      (by omega) view room' (loops ▸ read)
    have switched := branchSwitch (d := d) (wire := wire) (target := target) (ord := cells) (value := value)
      split stop hi fs (Layout.wordCounts cy) rs (by dsimp [stop]; omega)
    have popped := branchPop (d := d) (wire := wire) (target := target) (ord := cells) (value := value)
      stop hi fs (Layout.wordCounts cn) rs
    refine ⟨cz,entered.append (py.append (switched.append (pn.append (popped.append pz)))),?_⟩
    exact Layout.append (a := pc) (b := stop) (by dsimp [stop,split,start]; omega) rh
      (Layout.append (a := pc) (b := start) (z := stop) (by omega) (by dsimp [stop,split]; omega)
        (Layout.branchHead _ _ _ _ pos)
        (Layout.append (a := start) (b := split) (z := stop) (by dsimp [split]; omega) (by dsimp [stop]; omega) ty tn)) tz
  | @loop depth pc h tail count body rest inner xs read room child suffix ic is =>
    obtain ⟨pre,plen,part⟩ := item_parts read
    obtain ⟨_,rem,sh⟩ := rangeBytes_split wire pc hi (h::pre) (body++rest) valid bounded
      (by simpa [part] using view)
    simp only [List.length_cons,plen] at rem sh
    obtain ⟨bodySlice,restSlice,rh⟩ := rangeBytes_split _ _ _ _ _ sh bounded rem
    obtain ⟨bc,rc,liveHead⟩ := loopRegions read child suffix zone
    let start := pc+3
    let stop := start+body.length
    let pushed := Scan.Saved.mk true stop hi :: fs
    let saved := Layout.Repeat.mk body.length c.next.toUInt64 (count.toNat+1) :: rs
    have lp : Scan.loops pushed = depth.loops+1 := by simp [pushed,Scan.loops] at *; omega
    have ip : Scan.ifs pushed = depth.branches := by simpa [pushed,Scan.ifs] using ifs
    obtain ⟨cb,pb,tb⟩ := ic stop pushed (by dsimp [stop]; omega) (Nat.le_trans rh bounded)
      bodySlice lp ip active.tail borrow.tail bc (Layout.header target.toNat pc true c) saved
    let close := Layout.closeRepeat target.toNat start stop c.next (count.toNat+1) (value (Scan.loops fs)).toNat cb
    obtain ⟨cz,pz,tz⟩ := is hi fs rh bounded restSlice loops ifs active borrow rc close rs
    have startRoom : pc ≠ hi := by omega
    have entered := loopEnter (target := target) (ord := cells) (value := value) fs c rs
      startRoom view (loops ▸ room) (loops ▸ read)
    have wide : c.next ≤ cb.next := by have eq := tb.width; change cb.next = c.next + _ at eq; omega
    have take (j : Fin 4) (ix : j.val = Scan.loops fs) (hit : start ≤ target.toNat ∧ target.toNat < stop) :
        cells j = some (value j.val) := by
      obtain ⟨n,head⟩ := liveHead hit
      exact borrow.cellsOk 0 n j (by cases active <;> exact head) (by omega)
    have popped := loopPop (d := d) (wire := wire) start body.length hi c.next (count.toNat+1)
      fs cb rs wide take
    refine ⟨cz,entered.append (pb.append (popped.append pz)),?_⟩
    exact Layout.append (a := pc) (b := stop) (by dsimp [stop,start]; omega) rh
      (Layout.repeatBody target.toNat pc start stop (count.toNat+1) (value (Scan.loops fs)).toNat active.head?
        c cb _ (by dsimp [start]; omega) (by dsimp [stop]; omega) (loops ▸ borrow.values.head) tb) tz

end RegScript.CSource.ReleaseLayout
