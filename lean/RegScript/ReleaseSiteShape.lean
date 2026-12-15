import RegScript.ReleaseRangeWalk
import RegScript.ReleaseSite

namespace RegScript.ReleaseSite
open ReleaseControl

/-- A successful declared header with its exact physical operand bytes.
Special atoms keep their meaning as well as their encoded width. -/
inductive Item where
  | op (a : Atom) (args rest : Bytes)
  | branch (cond : UInt8) (width : Nat) (yes no rest : Bytes)
  | loop (count : UInt8) (body rest : Bytes)

def item (h : UInt8) (tail : Bytes) : Frame → Option Item
  | .special a rest => some (.op a (tail.take (tail.length-rest.length)) rest)
  | .ordinary (.op args rest) => some (.op (.ordinary h args) args rest)
  | .ordinary (.branch cond w yes no rest) => some (.branch cond w yes no rest)
  | .ordinary (.loop count body rest) => some (.loop count body rest)
  | .ordinary .success => none

def readItem (d : Directory) (loops : Nat) (h : UInt8) (tail : Bytes) :=
  (frame d false loops h tail).bind (item h tail)

def Item.physical : Item → Wire.Frame
  | .op _ args rest => .op args rest
  | .branch c w yes no rest => .branch c w yes no rest
  | .loop n body rest => .loop n body rest

theorem read_physical {d : Directory} {n h tail val} (ok : readItem d n h tail = some val) :
    ReleaseRange.physical d false n h tail = some val.physical := by
  unfold readItem at ok
  unfold ReleaseRange.physical
  cases rd : frame d false n h tail with
  | none => rw [rd] at ok; cases ok
  | some f =>
    rw [rd] at ok
    cases f with
    | special => cases ok; rfl
    | ordinary f => cases f <;> cases ok <;> rfl

/-- The decoded main is a sequence of original, disjoint byte ranges.
All instruction offsets remain absolute across either IF arm and REPEAT. -/
inductive Shape (d : Directory) : Depth → Nat → Bytes → List Instr → Prop where
  | nil (depth pc) : Shape d depth pc [] []
  | op {depth pc h tail a args rest code}
      (read : readItem d depth.loops h tail = some (.op a args rest))
      (suffix : Shape d depth (pc+1+args.length) rest code) :
      Shape d depth pc (h::tail) (.atom pc a::code)
  | branch {depth pc h tail cond n yes no rest ys ns rs}
      (read : readItem d depth.loops h tail = some (.branch cond n yes no rest))
      (room : depth.branches < RoutineDepth.conditionalLimit)
      (left : Shape d {depth with branches := depth.branches+1} (pc+n) yes ys)
      (right : Shape d {depth with branches := depth.branches+1} (pc+n+yes.length) no ns)
      (suffix : Shape d depth (pc+n+yes.length+no.length) rest rs) :
      Shape d depth pc (h::tail) (.branch cond ys ns::rs)
  | loop {depth pc h tail count body rest inner rs}
      (read : readItem d depth.loops h tail = some (.loop count body rest))
      (room : depth.loops < RoutineDepth.repeatLimit)
      (nested : Shape d {depth with loops := depth.loops+1} (pc+3) body inner)
      (suffix : Shape d depth (pc+3+body.length) rest rs) :
      Shape d depth pc (h::tail) (.loop count body.length inner::rs)

theorem shape_scan (d : Directory) (fuel pc : Nat) (depth : Depth) (bytes : Bytes) (rev code : List Instr)
    (scanned : scanRange d false fuel pc depth bytes rev = .code code) :
    ∃ more, code = rev.reverse ++ more ∧ Shape d depth pc bytes more := by
  induction fuel generalizing pc depth bytes rev code with
  | zero =>
    cases bytes with
    | nil => cases scanned; exact ⟨[],by simp,.nil ..⟩
    | cons => cases scanned
  | succ fuel ih =>
    cases bytes with
    | nil => cases scanned; exact ⟨[],by simp,.nil ..⟩
    | cons h tail =>
      simp only [scanRange] at scanned
      cases rd : frame d false depth.loops h tail with
      | none => rw [rd] at scanned; cases scanned
      | some f =>
        rw [rd] at scanned
        have checked : readItem d depth.loops h tail = item h tail f := by simp [readItem,rd]
        cases f with
        | special a rest =>
          obtain ⟨more,eq,r⟩ := ih _ _ _ _ _ scanned
          have part := frame_parts _ _ _ _ _ _ rd
          have len := congrArg List.length part
          simp at len
          have shift : pc+1+(tail.take (tail.length-rest.length)).length = pc+1+tail.length-rest.length := by simp; omega
          refine ⟨_,by simpa using eq,.op checked (shift ▸ r)⟩
        | ordinary g =>
          cases g with
          | success => cases scanned
          | op args rest =>
            obtain ⟨more,eq,r⟩ := ih _ _ _ _ _ scanned
            exact ⟨_,by simpa using eq,.op checked r⟩
          | loop last body rest =>
            dsimp only at scanned
            split at scanned <;> try contradiction
            rename_i room
            cases sub : scanRange d false fuel (pc+3) {depth with loops := depth.loops+1} body [] with
            | invalid | success => rw [sub] at scanned; cases scanned
            | code xs =>
              rw [sub] at scanned
              obtain ⟨inner,orig,children⟩ := ih _ _ _ _ _ sub
              simp at orig
              subst xs
              obtain ⟨more,eq,r⟩ := ih _ _ _ _ _ scanned
              exact ⟨_,by simpa using eq,.loop checked (by omega) children r⟩
          | branch cond n yes no rest =>
            dsimp only at scanned
            split at scanned <;> try contradiction
            rename_i room
            let deeper := {depth with branches := depth.branches+1}
            cases left : scanRange d false fuel (pc+n) deeper yes [] with
            | invalid | success => rw [show {depth with branches := depth.branches+1} = deeper from rfl,left] at scanned; cases scanned
            | code ys =>
              rw [show {depth with branches := depth.branches+1} = deeper from rfl,left] at scanned
              cases right : scanRange d false fuel (pc+n+yes.length) deeper no [] with
              | invalid | success => rw [right] at scanned; cases scanned
              | code ns =>
                rw [right] at scanned
                obtain ⟨l,orig,leftShape⟩ := ih _ _ _ _ _ left
                simp at orig; subst ys
                obtain ⟨r,orig,rightShape⟩ := ih _ _ _ _ _ right
                simp at orig; subst ns
                obtain ⟨more,eq,rest⟩ := ih _ _ _ _ _ scanned
                exact ⟨_,by simpa using eq,.branch checked (by omega) leftShape rightShape rest⟩

theorem mainShape (d : Directory) {code} (ok : scan d false d.main = .code code) :
    Shape d ⟨0,0⟩ 0 d.main code := by
  obtain ⟨suffix,eq,shape⟩ := shape_scan d _ _ _ _ _ _ ok
  simpa only [List.reverse_nil,List.nil_append] using eq ▸ shape

end RegScript.ReleaseSite
