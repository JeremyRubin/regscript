import RegScript.ReleasePartitions
import RegScript.Nano.Program.CompiledScan

namespace RegScript.NanoBase.ProgramTokens
open ReleaseControl

/-- A record names the byte ranges its instruction owns. Atom operands
are carried as a payload and never consulted to decide the next range. -/
inductive Token where
  | invalid | marker
  | atom (width : Nat) (operand : Atom)
  | loop (last : UInt8) (size : Nat)
  | branch (cond : UInt8) (header yes no : Nat)

abbrev Reader := Nat → Nat → Nat → Token

def token (h : UInt8) (tail : Bytes) : Option ReleaseControl.Frame → Token
  | none => .invalid
  | some (.ordinary .success) => .marker
  | some (.ordinary (.op args _)) => .atom (1+args.length) (.ordinary h args)
  | some (.special a rest) => .atom (1+tail.length-rest.length) a
  | some (.ordinary (.loop last body _)) => .loop last body.length
  | some (.ordinary (.branch cond size yes no _)) => .branch cond size yes.length no.length

def sourceUsing (reader : FrameReader) (d : Directory) (mode : Option Nat) (wire : Bytes) : Reader := fun start len loops =>
  match (wire.drop start).take len with
  | [] => .invalid
  | h::tail => token h tail (reader d mode loops h tail)

def source (d : Directory) (mode : Option Nat) (wire : Bytes) : Reader := fun start len loops =>
  match (wire.drop start).take len with
  | [] => .invalid
  | h::tail => token h tail (CompiledScan.read d mode loops h tail)

def range (read : Reader) (mode : Bool) : Nat → Nat → Nat → Depth → List Instr → Parsed
  | _,_,0,_,rev => .code rev.reverse
  | 0,_,_+1,_,_ => .invalid
  | fuel+1,start,n+1,depth,rev =>
    match read start (n+1) depth.loops with
    | .invalid => .invalid
    | .marker => .success
    | .atom w a => range read mode fuel (start+w) (n+1-w) depth (.atom start a::rev)
    | .loop last size =>
      if depth.loops≥RoutineDepth.repeatLimit then .invalid else
      match range read mode fuel (start+3) size {depth with loops:=depth.loops+1} [] with
      | .code xs => range read mode fuel (start+3+size) (n+1-3-size) depth (.loop last size xs::rev)
      | other => other
    | .branch cond head yes no =>
      if depth.branches≥RoutineDepth.conditionalLimit then .invalid else
      let inner := {depth with branches:=depth.branches+1}
      match range read mode fuel (start+head) yes inner [] with
      | .code ys =>
        match range read mode fuel (start+head+yes) no inner [] with
        | .code ns => range read mode fuel (start+head+yes+no) (n+1-head-yes-no) depth (.branch cond ys ns::rev)
        | other => other
      | other => other

private def parts (bs : Bytes) : ReleaseControl.Frame → Prop
  | .ordinary f => f.partitions bs
  | .special _ r => r <:+ bs

def Partitions (reader : FrameReader) : Prop :=
  ∀ d mode loops h bs f, reader d mode loops h bs = some f →
    (ReleaseControl.Frame.physical bs f).partitions bs

private theorem compiledParts : Partitions CompiledScan.read := by
  rw [CompiledScan.read_eq, Scanner.frame_eq]
  exact ReleaseControl.frame_parts

private theorem partition {reader : FrameReader} (safe : Partitions reader) (d : Directory) (mode : Option Nat) (loops : Nat) (h : UInt8) (bs : Bytes) (f : ReleaseControl.Frame)
    (ok : reader d mode loops h bs=some f) : parts bs f := by
  have bounds := safe _ _ _ _ _ _ ok
  cases f with
  | ordinary => exact bounds
  | special a r => exact ⟨_,bounds.symm⟩

theorem special_suffix (d : Directory) (mode : Option Nat) (loops : Nat) (h : UInt8) (tail : Bytes) (a : Atom) (rest : Bytes)
    (read : Scanner.frame d mode loops h tail = some (.special a rest)) : rest <:+ tail :=
  partition compiledParts d mode loops h tail (.special a rest) ((congrFun (congrFun (congrFun (congrFun (congrFun
    CompiledScan.read_eq d) mode) loops) h) tail).trans read)

def Token.fits (len : Nat) : Token → Prop
  | .invalid | .marker => True
  | .atom w _ => 0<w ∧ w≤len
  | .loop _ n => 3+n≤len
  | .branch _ h y n => 0<h ∧ h+y+n≤len

theorem sourceUsing_fits {reader : FrameReader} (safe : Partitions reader)
    (d : Directory) (mode : Option Nat) (wire : Bytes) (start len loops : Nat) :
    (sourceUsing reader d mode wire start len loops).fits len := by
  unfold sourceUsing
  have limit : ((wire.drop start).take len).length≤len := by simp; omega
  cases w : (wire.drop start).take len with
  | nil => trivial
  | cons h tail =>
    simp only [w,List.length_cons] at limit
    change (token h tail (reader d mode loops h tail)).fits len
    cases hd : reader d mode loops h tail with
    | none => trivial
    | some f =>
      have shape := partition safe _ _ _ _ _ _ hd
      cases f with
      | special _ rest =>
        have bound := (show rest <:+ tail from shape).length_le
        change 0<1+tail.length-rest.length ∧ 1+tail.length-rest.length≤len
        omega
      | ordinary wf =>
        cases wf with
        | success => trivial
        | op as rest =>
          change tail=as++rest at shape
          simp only [shape,List.length_append] at limit
          change 0<1+as.length ∧ 1+as.length≤len
          omega
        | loop last body rest =>
          obtain ⟨pre,hp,rfl⟩ := shape
          simp only [List.length_append,hp] at limit
          change 3+body.length≤len
          omega
        | branch cond head yes no rest =>
          obtain ⟨pre,hp,rfl⟩ := shape
          simp only [List.length_append] at limit
          change 0<head ∧ head+yes.length+no.length≤len
          omega

theorem source_fits (d : Directory) (mode : Option Nat) (wire : Bytes) (start len loops : Nat) :
    (source d mode wire start len loops).fits len :=
  sourceUsing_fits compiledParts d mode wire start len loops

/-- The anchored subrange always denotes exactly its bytes in the
original program. Child bounds use these absolute offsets. -/
def At (wire : Bytes) (start : Nat) (segment : Bytes) :=
  ∃ pre post : Bytes, pre.length=start ∧ wire=pre++segment++post

theorem At.view {wire s : Bytes} {start : Nat} (atS : At wire start s) :
    (wire.drop start).take s.length = s := by
  obtain ⟨pre,post,rfl,rfl⟩ := atS
  simp [List.append_assoc]

theorem At.child {wire s : Bytes} {start : Nat} (atS : At wire start s)
    (a child rest : Bytes) (h : s=a++child++rest) : At wire (start+a.length) child := by
  obtain ⟨pre,post,rfl,rfl⟩ := atS
  exact ⟨pre++a,rest++post,by simp,by simp [h,List.append_assoc]⟩

private theorem anchored {reader : FrameReader} (safe : Partitions reader)
    (d : Directory) (mode : Option Nat) (wire : Bytes) (fuel start : Nat) (s : Bytes)
    (depth : Depth) (rev : List Instr) (anchor : At wire start s) :
    range (sourceUsing reader d mode wire) mode.isSome fuel start s.length depth rev =
      ReleaseControl.scanRange d mode fuel start depth s rev reader := by
  induction fuel generalizing start s depth rev with
  | zero => cases s <;> rfl
  | succ fuel ih =>
    cases s with
    | nil => rfl
    | cons h tail =>
      have read : sourceUsing reader d mode wire start (tail.length+1) depth.loops =
          token h tail (reader d mode depth.loops h tail) := by
        unfold sourceUsing; rw [show tail.length+1=(h::tail).length from rfl,anchor.view]
      simp only [List.length_cons,range,read,ReleaseControl.scanRange]
      cases hd : reader d mode depth.loops h tail with
      | none => rfl
      | some f =>
        have partitioned := partition safe _ _ _ _ _ _ hd
        cases f with
        | special a r =>
          obtain ⟨pre,joined⟩ := partitioned
          have loc := anchor.child (h::pre) r [] (by simp [← joined])
          have len : tail.length=pre.length+r.length := by rw [← joined]; simp
          simp only [List.length_cons] at loc
          simp only [token]
          rw [show 1+tail.length-r.length = pre.length+1 by omega,show tail.length+1-(pre.length+1)=r.length by omega]
          rw [ih _ _ _ _ loc]
          congr 1 <;> omega
        | ordinary wf =>
          cases wf with
          | success => rfl
          | op args r =>
            change tail=args++r at partitioned
            have loc := anchor.child (h::args) r [] (by simp [partitioned])
            have len : tail.length=args.length+r.length := by simp [partitioned]
            simp only [List.length_cons] at loc
            simp only [token]
            rw [show 1+args.length=args.length+1 by omega,show tail.length+1-(args.length+1)=r.length by omega,
              ih _ _ _ _ loc]
            congr 1 <;> omega
          | loop last body r =>
            obtain ⟨pre,hp,joined⟩ := partitioned
            have inside := anchor.child (h::pre) body r (by simp [joined,List.append_assoc])
            have afterBody := anchor.child ((h::pre)++body) r [] (by simp [joined,List.append_assoc])
            simp only [List.length_cons,List.length_append,hp] at inside afterBody
            have after' : At wire (start+3+body.length) r := by simpa only [Nat.reduceAdd,Nat.add_assoc] using afterBody
            have inside' : At wire (start+3) body := inside
            have len : tail.length=2+body.length+r.length := by simp [joined,hp]; omega
            simp only [token,ih _ _ _ _ inside',show tail.length+1-3-body.length=r.length by omega,
              ih _ _ _ _ after']
            split <;> first | rfl | split <;> rfl
          | branch cond size yes no r =>
            obtain ⟨pre,hp,joined⟩ := partitioned
            have beginYes := anchor.child (h::pre) yes (no++r) (by simp [joined,List.append_assoc])
            have beginNo := anchor.child ((h::pre)++yes) no r (by simp [joined,List.append_assoc])
            have afterBoth := anchor.child (((h::pre)++yes)++no) r [] (by simp [joined,List.append_assoc])
            have size' : pre.length+1=size := by omega
            simp only [List.length_cons,List.length_append,size'] at beginYes beginNo afterBoth
            have no' : At wire (start+size+yes.length) no := by simpa [Nat.add_assoc] using beginNo
            have both' : At wire (start+size+yes.length+no.length) r := by simpa [Nat.add_assoc] using afterBoth
            have len : tail.length+1=size+yes.length+no.length+r.length := by simp [joined]; omega
            simp only [token,ih _ _ _ _ beginYes,ih _ _ _ _ no',
              show tail.length+1-size-yes.length-no.length=r.length by omega,ih _ _ _ _ both']
            split <;> first | rfl | split <;> first | rfl | split <;> rfl

/-- Directory offsets are byte positions in a shared backing program.
Each arm and nested operand is limited to its selected interval. -/
theorem window_eq (d : Directory) (mode : Option Nat) (wire : Bytes) (start len : Nat)
    (room : start+len≤wire.length) :
    range (source d mode wire) mode.isSome len start len ⟨0,0⟩ [] =
      ReleaseControl.scanRange d mode len start ⟨0,0⟩ ((wire.drop start).take len) [] Scanner.frame := by
  let segment := (wire.drop start).take len
  have fit : segment.length=len := by simp [segment,Nat.min_eq_left (by omega : len≤wire.length-start)]
  have anchoredAt : At wire start segment := by
    refine ⟨wire.take start,(wire.drop start).drop len,?_,?_⟩
    · simp [Nat.min_eq_left (by omega : start≤wire.length)]
    · simp only [segment,List.append_assoc,List.take_append_drop]
  change range (sourceUsing CompiledScan.read d mode wire) _ _ _ _ _ _ = _
  have hit := anchored compiledParts d mode wire len start segment ⟨0,0⟩ [] anchoredAt
  rw [fit] at hit
  rw [← CompiledScan.read_eq]
  exact hit

def scan (d : Directory) (mode : Option Nat) (wire : Bytes) : Parsed :=
  range (source d mode wire) mode.isSome wire.length 0 wire.length ⟨0,0⟩ []

theorem scanUsing_eq {reader : FrameReader} (safe : Partitions reader)
    (d : Directory) (mode : Option Nat) (wire : Bytes) :
    range (sourceUsing reader d mode wire) mode.isSome wire.length 0 wire.length ⟨0,0⟩ [] =
      ReleaseControl.scan d mode wire reader :=
  anchored safe d mode wire wire.length 0 wire ⟨0,0⟩ [] ⟨[],[],rfl,by simp⟩

theorem scan_eq (d : Directory) (mode : Option Nat) (wire : Bytes) :
    scan d mode wire = ReleaseControl.scan d mode wire Scanner.frame := by
  rw [← CompiledScan.read_eq]
  exact scanUsing_eq compiledParts d mode wire

end RegScript.NanoBase.ProgramTokens
