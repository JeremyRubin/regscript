import RegScript.NanoWalkSite
import RegScript.ReleaseSite

open RegScript RegScript.NanoBase

namespace SiteCheck

private abbrev spare (n : Nat) := 8*n+320
private abbrev memory (n : Nat) := ProgramFrame.size n+spare n
private def extra (n : Nat) := Product.right (ProgramFrame.size n) (spare n)
private def at_ (n off size : Nat) (h : off+size≤320) : Layout size (memory n) :=
  (extra n).inside (Layout.slice (8*n+off) (by dsimp [spare]; omega))
private def raw (n : Nat) (i : Nat) (j : Fin 8) :=
  if h : i<n then (extra n).pin ⟨8*i+j.val,by have := j.isLt; unfold spare; omega⟩ else (at_ n 0 32 (by decide)).pin 0
private def pins (n : Nat) : TapeWalk.Pins n (memory n) :=
  let table := Product.left (ProgramFrame.size n) (spare n)
  let pos := at_ n 0 32 (by decide)
  let longer := at_ n 128 64 (by decide)
  let ord := fun (i : Fin RoutineDepth.repeatLimit) => at_ n (192+8*i.val) 8 (by have := i.isLt; unfold RoutineDepth.repeatLimit at this; omega)
  ⟨table,table,raw n,pos,pos,pos,pos.pin 0,longer,ord,pos.pin 0,longer,0,fun _ => pos.pin,fun _ => pos.pin⟩

private def directory (bs : Bytes) : ReleaseDirectory.Directory := ⟨⟨0,none⟩,[],0,[],bs⟩

/-- The site arm reads an authenticated scanner table and physical bytes.
The leading bytes force its PC and its main-relative offset to differ. -/
private def physical (leading xs : Bytes) (outer : List Nat) (pc : Nat) : Option Nat :=
  let bs := leading++xs
  let n := bs.length
  let src := ProgramTokens.source (directory xs) false bs
  let init := fun i : Fin (spare n) =>
    if i.val<8*n then (bs[i.val/8]?.getD 0).toBitVec.getLsbD (i.val%8) else
      let k := i.val-8*n
      if k<32 then leading.length.testBit k
      else if k<64 then xs.length.testBit (k-32)
      else if 192≤k ∧ k<224 then (outer[(k-192)/8]?.getD 0).testBit ((k-192)%8) else false
  let f := Product.pack (ProgramFrame.inputFrame n src false) init
  let out := at_ n 64 32 (by decide)
  let action := WalkSite.plan (pins n) (at_ n 0 32 (by decide)).pin (at_ n 32 32 (by decide)).pin (leading.length+pc) out
  (ControlBranch.eval action f).map fun g => (CandidateProbe.bits (out.get g)).toNat

private def expect (leading xs : Bytes) (ord : List Nat) (pc expected : Nat) : IO Unit := do
  let scalar := physical leading xs ord pc
  let release := ReleaseSite.siteAt (directory xs) ord.reverse pc
  unless scalar==some expected ∧ release==some expected do
    throw (IO.userError s!"site {pc} in {xs}, ordinals {ord}: scalar {scalar}, release {release}, expected {expected}")

private def blocked (xs : Bytes) := match ProgramTokens.range (ProgramTokens.source (directory xs) true xs) true
    xs.length 0 xs.length ⟨0,0⟩ [] with
  | .invalid => true
  | _ => false

end SiteCheck

open SiteCheck in
def main : IO Unit := do
  let leading : Bytes := [0,2,3,2,11,17,7]
  let here : Bytes := [0xb0,0x1b,0xff]
  let save : Bytes := [0xb0,0x1b,0xfe,2]
  let op : Bytes := [0xd0,1]
  let repeat_ := fun last (body : Bytes) => [0x50,last,body.length.toUInt8]++body
  let conditional := fun (yes no : Bytes) => [0xb0,0x14,0,yes.length.toUInt8,no.length.toUInt8]++yes++no
  SiteCheck.expect leading here [] 0 0
  SiteCheck.expect leading (op++save) [] 2 1
  SiteCheck.expect leading (repeat_ 2 (op++here)++save) [2] 5 5
  SiteCheck.expect leading (repeat_ 2 (op++here)++save) [] 8 6
  let inner := repeat_ 2 (op++save)
  let nested := repeat_ 1 (op++inner++op)++here
  SiteCheck.expect leading nested [1,2] 10 14
  SiteCheck.expect leading nested [] (nested.length-3) 16
  let branch := conditional (repeat_ 3 op) (op++here)
  SiteCheck.expect leading branch [] (branch.length-3) 6
  unless SiteCheck.blocked here && SiteCheck.blocked save do
    throw (IO.userError "A definition containing SIGSITE was admitted")
  IO.println "7 located sites and 2 definition-mode rejections matched release"
