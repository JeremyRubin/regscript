import RegScript.ReleaseControl

namespace RegScript.ReleaseReplay
open ReleaseControl

/-- Machine effects of an executed header, before entering its borrowed code
range. The walker owns the instruction cursor, active frames and ordinals. -/
inductive Action (σ : Type) where
  | atom (s : σ)
  | branch (yes : Bool) (s : σ)
  | loop (s : σ)

def enter (e : Effects σ) (call : Invoke σ) (ords : List Nat) (ifs offset : Nat)
    (header : UInt8) (s : σ) (f : Frame) : Option (Action σ) := do
  let s := e.dispatch (← e.debit 1 s)
  match f with
  | .special a _ => return .atom (← runAtom e call ords ifs offset s a)
  | .ordinary (.op args _) => return .atom (← e.ordinary ords offset header args s)
  | .ordinary (.loop _ body _) =>
    guard (body.length > 0)
    return .loop (← e.debit ((body.length+7)/8) s)
  | .ordinary (.branch cond _ _ _ _) =>
    let (value, s) ← e.source ords cond s
    return .branch (← branchTruth cond value) s
  | .ordinary .success => none

/-- Execution reads the selected IF range and rereads a REPEAT body for
every visit. An offset always refers to the immutable enclosing program. -/
def range (d : Directory) (definition : Option Nat) (e : Effects σ) (call : Invoke σ) :
    Nat → Nat → Depth → Bytes → List Nat → Nat → σ → optParam FrameReader frame → Option σ
  | _, _, _, [], _, _, s, _ => some s
  | 0, _, _, _::_, _, _, _, _ => none
  | fuel+1, pos, depth, h::tail, ords, ifs, s, reader => do
    let f ← reader d definition depth.loops h tail
    let action ← enter e call ords ifs pos h s f
    match f, action with
    | .special _ rest, .atom u =>
      range d definition e call fuel (pos+1+tail.length-rest.length) depth rest ords ifs u reader
    | .ordinary (.op args rest), .atom u =>
      range d definition e call fuel (pos+1+args.length) depth rest ords ifs u reader
    | .ordinary (.loop last body rest), .loop u =>
      let inner := {depth with loops := depth.loops+1}
      let v ← (List.range (last.toNat+1)).foldlM (fun st ord =>
        range d definition e call fuel (pos+3) inner body (ord::ords) ifs st reader) u
      range d definition e call fuel (pos+3+body.length) depth rest ords ifs v reader
    | .ordinary (.branch _ n yes no rest), .branch truth u =>
      let inner := {depth with branches := depth.branches+1}
      let v ← if truth then range d definition e call fuel (pos+n) inner yes ords (ifs+1) u reader
        else range d definition e call fuel (pos+n+yes.length) inner no ords (ifs+1) u reader
      range d definition e call fuel (pos+n+yes.length+no.length) depth rest ords ifs v reader
    | _,_ => none

end RegScript.ReleaseReplay
