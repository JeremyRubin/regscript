import RegScript.Nano.Hashing.DigestEvaluation
import RegScript.Nano.Walk.Segments
import RegScript.Nano.Walk.Payload

namespace RegScript.NanoBase.WalkHashOps
open OperandFrame ControlBranch

abbrev Data := (Width+(Width+Width))+WalkSegments.Buffer
abbrev width := Data+WalkSha.width
abbrev Charge (m : Nat) := Nat → Nat → Nat → Plan m

def data (w : Layout width m) := w.inside (Product.left Data WalkSha.width)
def sha (w : Layout width m) := w.inside (Product.right Data WalkSha.width)
private def rows := Product.left (Width+(Width+Width)) WalkSegments.Buffer
def node := rows.inside (Product.left Width (Width+Width))
private def other := rows.inside (Product.right Width (Width+Width))
def indexRow := other.inside (Product.left Width Width)
def temp := other.inside (Product.right Width Width)
def buffer := Product.right (Width+(Width+Width)) WalkSegments.Buffer

private def lift (src : Layout n m) : Source n → Source m
  | .literal b => .literal b
  | .pin i => .pin (src.pin i)

private def code (p : WalkPayload.Ports n m bs cs) (pc : Nat) (i : Fin 8) := p.source.pin (p.code pc i)

def rowByte (r : Layout Width Data) (i : Nat) (j : Fin 8) := WalkFields.payload r i j.val
def prefixByte (i : Nat) (j : Fin 8) := lift buffer (WalkSegments.byte i j)

private theorem adjacent (a b : Nat) : before (Product.left a b) (Product.right a b) :=
  fun i => by simp [Product.left,Product.right,Layout.slice,Nat.not_le_of_gt i.isLt]

theorem dataBeforeSha (w : Layout width m) : before (data w) (sha w) :=
  embedding_before w _ _ (adjacent _ _)

private def rowAction (w : Layout width m) (size : Nat) : Checked m where
  body _ := (sha w).load ((data w).inside node) (WalkFields.row size (fun byte bit => WalkSha.digestPin byte ⟨bit%8,by omega⟩)) (List.finRange Width)
  evaluate f := some (((data w).inside node).put f (fun i =>
    (WalkFields.row size (fun byte bit => WalkSha.digestPin byte ⟨bit%8,by omega⟩) i).read ((sha w).get f)))
  correct f := Layout.load_all _ _ (fun i => by simp [Layout.inside,before_symm _ _ (dataBeforeSha w) i]) _ _

def digestRow (w : Layout width m) (size : Nat) : Checked m :=
  (rowAction w size).withRegions [.layout ((data w).inside node)] (by
    intro f g ran j miss
    have off := PinRegion.local_none (l := (data w).inside node) (miss _ (by simp))
    cases ran
    simp [Layout.put,off])

def hash (w : Layout width m) (size len : Nat) (input : Nat → Fin 8 → Source Data) : Plan m :=
  (Plan.checked (WalkSha.compiledDigest (data w) input len (sha w) (dataBeforeSha w))).seq (.checked (digestRow w size))

def writeNode (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (dst : Nat) :=
  WalkValue.write p.store ((data w).inside node) (by omega) dst

def gather (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (pc stop cap : Nat) (next : WalkSegments.Next m) :=
  WalkSegments.plan p.store ((data w).inside temp) ((data w).inside buffer) short (code p) p.fee pc stop cap next

def hashVector (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (charge : Charge m) (dst pc len : Nat) : Plan m :=
  .word (code p (pc+1)) 255 fun field =>
    let size := field%32+1
    let count := field/32
    let next : WalkSegments.Next m := fun used parts =>
      (charge (Compute.blocks used+VM.units parts) 1 (Compute.blocks used)).seq
        ((hash w size used prefixByte).seq (writeNode p w short dst))
    if count=0 then gather p w short (pc+2) (pc+len) 1024 next
    else if pc+2+count=pc+len then
      (p.fee.plan (VM.units count)).seq
        (WalkSegments.gather p.store ((data w).inside temp) ((data w).inside buffer)
          short (code p) p.fee 1024 next count (pc+2) 0 0)
    else WalkValue.fail

def join (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (dst pc len : Nat) : Plan m :=
  gather p w short (pc+1) (pc+len) 520 fun used _ =>
    let table := (data w).inside buffer
    let out := (data w).inside node
    (p.fee.plan (VM.units used)).seq
      ((table.loadPlan out (WalkFields.row used (fun i j => WalkSegments.byte i ⟨j%8,by omega⟩))).seq (writeNode p w short dst))

def doubleHash (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (charge : Charge m) (dst pc len : Nat) : Plan m :=
  if len=3 then .word (code p (pc+2)) 255 fun tag =>
    let r := (data w).inside node
    WalkValue.source p.store r short p.fee tag (.word (rowSize r.pin) 520 fun size =>
      (charge (VM.policyHashWork 14 size) 2 (Compute.blocks size+1)).seq
        ((hash w 32 size (rowByte node)).seq ((hash w 32 32 (rowByte node)).seq (writeNode p w short dst))))
  else WalkValue.fail

def allZero (row : Layout Width m) (n : Nat) (next : Plan m) : Plan m :=
  (List.range n).foldr (fun i tail => .word (fun j : Fin 8 => row.pin ⟨11+8*(i%520)+j.val,by have := j.isLt; change _<4171; omega⟩)
    0 (fun _ => tail)) next

def lowByte (r : Layout Width m) (size : Nat) (next : Nat → Plan m) : Plan m :=
  if size=0 then next 0 else allZero r (size-1) (.word (fun j : Fin 8 =>
    r.pin ⟨11+8*((size-1)%520)+j.val,by have := j.isLt; change _<4171; omega⟩) 255 next)

def chainMessage (pre addressWidth step i : Nat) (j : Fin 8) : Source Data :=
  if i<pre then prefixByte i j else if i<pre+addressWidth then
    .literal (step.testBit (8*(pre+addressWidth-1-i)+j.val)) else rowByte node (i-pre-addressWidth) j

def chainSteps (w : Layout width m) (pre addressWidth size : Nat) (next : Plan m) : Nat → Nat → Plan m
  | 0, _ => next
  | rounds+1, step =>
    (hash w size (pre+addressWidth+size) (chainMessage pre addressWidth step)).seq
      (chainSteps w pre addressWidth size next rounds (step+1))

def chain (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (charge : Charge m)
    (dst pc len : Nat) : Plan m :=
  let a := (data w).inside node
  let b := (data w).inside indexRow
  .word (code p (pc+1)) 255 fun stateSel => WalkValue.source p.store a short p.fee stateSel
    (.word (code p (pc+2)) 255 fun startSel => WalkValue.source p.store b short p.fee startSel
      (.word (rowSize b.pin) 8 fun indexSize => lowByte b indexSize fun first =>
        .word (code p (pc+3)) 255 fun stop => .word (code p (pc+4)) 255 fun packed =>
          let width := 1+packed/32
          let size := 1+packed%32
          .word (rowSize a.pin) size fun n => if n≠size ∨ stop<first then WalkValue.fail else
            gather p w short (pc+5) (pc+len) (1024-width-size) fun used parts =>
              if parts>62 then WalkValue.fail else
                let rounds := stop-first
                let blockLen := used+width+size
                (charge (Compute.chain used parts width size rounds) rounds (rounds*Compute.blocks blockLen)).seq
                  (chainSteps w used width size (writeNode p w short dst) rounds first)))

def indexBit (size bit : Nat) : Source Data :=
  if bit<8*size then WalkFields.payload indexRow (size-1-bit/8) (bit%8) else .literal false

def address (len indexSize width level shift : Nat)
    (tail : Nat → Fin 8 → Source Data) (pc : Nat) (j : Fin 8) : Source Data :=
  if pc<len then prefixByte pc j else
  if pc<len+width then .literal (level.testBit (8*(len+width-1-pc)+j.val)) else
  if pc<len+2*width then indexBit indexSize (shift+8*(len+2*width-1-pc)+j.val)
  else tail (pc-len-2*width) j

def children (size : Nat) (swap : Bool) (pc : Nat) (j : Fin 8) : Source Data :=
  if pc<size then rowByte (if swap then temp else node) pc j
  else rowByte (if swap then node else temp) (pc-size) j

def parentHash (w : Layout width m) (len indexSize width size level : Nat) : Plan m :=
  let input := fun swap => address len indexSize width (level+1) (level+1) (children size swap)
  let parent := len+2*width+2*size
  match indexBit indexSize level with
  | .literal b => hash w size parent (input b)
  | .pin pin => .branch ((data w).pin pin) (hash w size parent (input true)) (hash w size parent (input false))

def pathSteps (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (pos len indexSize width size : Nat)
    (next : Plan m) : Nat → Nat → Plan m
  | 0,_ => next
  | d+1,level =>
    let copy := p.source.loadPlan ((data w).inside temp) (LiteralRow.pins p.stream (pos+level*size) size)
    copy.seq ((parentHash w len indexSize width size level).seq
      (pathSteps p w pos len indexSize width size next d (level+1)))

def levels (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (pos len indexSize width size depth dst : Nat) : Plan m :=
  pathSteps p w pos len indexSize width size (writeNode p w short dst) depth 0

def pathNode (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs)
    (charge : Charge m) (sel dst len indexSize width size depth leaf : Nat) : Plan m :=
  let a := (data w).inside node
  let parent := len+2*width+2*size
  let runNode := fun pos =>
    let siblings := pos+(if sel=255 then size else 0)
    if siblings+depth*size≤p.length then
      let work := Compute.path parent depth leaf
      let blocks := depth*Compute.blocks parent+leaf*Compute.blocks (parent-size)
      let start := if leaf=0 then (Plan.action .skip) else
        hash w size (parent-size) (address len indexSize width 0 0 (rowByte node))
      let walk := (Plan.action (WalkBank.setWord p.cursor (siblings+depth*size))).seq
        ((charge work (depth+leaf) blocks).seq (start.seq (levels p w short siblings len indexSize width size depth dst)))
      if sel=255 then (Plan.action (p.source.load a (LiteralRow.pins p.stream pos size) (List.finRange Width))).seq walk
      else WalkValue.source p.store a short p.fee sel (.word (rowSize a.pin) size fun n => if n=size then walk else WalkValue.fail)
    else WalkValue.fail
  if parent≤1024 then .word p.cursor.pin p.length runNode else WalkValue.fail

def path (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (charge : Charge m)
    (dst pc len : Nat) : Plan m :=
  let a := (data w).inside temp
  let b := (data w).inside indexRow
  if len=6 then .word (code p (pc+1)) 255 fun pre => WalkValue.source p.store a short p.fee pre
    (.word (rowSize a.pin) 520 fun used => WalkSegments.append a ((data w).inside buffer) 520 0 used
      (.word (code p (pc+2)) 255 fun idx => WalkValue.source p.store b short p.fee idx
        (.word (rowSize b.pin) 8 fun indexSize => .word (code p (pc+3)) 255 fun mode =>
          .word (code p (pc+4)) 255 fun packed => .word (code p (pc+5)) 255 fun sel =>
            let width := 1+packed/32
            allZero b (indexSize-width) (pathNode p w short charge sel dst used indexSize width
              (1+packed%32) (mode%128) (mode/128)))))
  else WalkValue.fail

def plan (p : WalkPayload.Ports n m bs cs) (w : Layout width m) (short : 8≤bs) (charge : Charge m)
    (next : UInt8 → Nat → Nat → Plan m) (h : UInt8) (pc len : Nat) : Plan m :=
  let dst := h.toNat%16
  match h.toNat/16 with
  | 1 => hashVector p w short charge dst pc len
  | 7 => path p w short charge dst pc len
  | 6 => join p w short dst pc len
  | 14 => chain p w short charge dst pc len
  | 11 => .word (code p (pc+1)) 255 fun k => if k=14 then doubleHash p w short charge dst pc len else next h pc len
  | _ => next h pc len

end RegScript.NanoBase.WalkHashOps
