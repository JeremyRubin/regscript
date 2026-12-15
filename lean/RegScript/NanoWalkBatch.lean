import RegScript.NanoBatchAge
import RegScript.NanoBatchFrame
import RegScript.NanoControlBranch
import RegScript.NanoStoreFrame

namespace RegScript.NanoBase.WalkBatch
open ControlBranch OperandFrame

attribute [local irreducible] BatchAge.width
set_option maxRecDepth 4096

/-- BATCH is forbidden inside definitions, so its cursor file can be
shared by all BATCH sites. Callees use the ordinary register/bank file. -/
private abbrev dataWidth := 32+4+4+8+8+255*32
private abbrev aux := 64+(33+BatchAge.width)
abbrev width := dataWidth+aux

private def field (p : Layout width m) (o w : Nat) (h : o+w≤dataWidth) :=
  (p.inside (Product.left dataWidth aux)).inside (Layout.slice o h : Layout w dataWidth)

private def pc (p : Layout width m) := field p 0 32 (by decide)
private def arity (p : Layout width m) := field p 32 4 (by decide)
private def dest (p : Layout width m) := field p 36 4 (by decide)
private def routine (p : Layout width m) := field p 40 8 (by decide)
private def visit (p : Layout width m) := field p 48 8 (by decide)
private def age (p : Layout width m) (i : Fin 255) := field p (56+i.val*32) 32 (by have := i.isLt; unfold dataWidth; omega)

private def math (p : Layout width m) := p.inside (Product.right dataWidth aux)
private def args (p : Layout width m) := (math p).inside (Product.left 64 (33+BatchAge.width))
private def computed (p : Layout width m) := ((math p).inside (Product.right 64 _)).inside (Product.left 33 BatchAge.width)
private def work (p : Layout width m) := ((math p).inside (Product.right 64 _)).inside (Product.right 33 BatchAge.width)

structure Locations (n m storeWidth scratchWidth : Nat) where
  source : Layout n m
  bytes : UlebSelect.BytePins n
  routines : Fin 32 → Fin m
  state : Layout storeWidth m
  scratch : Layout scratchWidth m

abbrev Ports (n m banks cells : Nat) := Locations n m (StoreFrame.size banks cells) width

private def getByte (p : Ports n m bs cs) (atByte : Nat) (i : Fin 8) := p.source.pin (p.bytes atByte i)
private def stop : Plan m := .action .reject
private def pass : Plan m := .action .skip
private def set (dst : Layout w m) (v : Nat) : Body m := dst.link (Product.constant fun i => v.testBit i.val)
private def copy (src dst : Layout w m) := src.load dst (fun i => .pin i) (List.finRange _)

private def equal (p : Layout w m) (v : Nat) (yes no : Plan m) : Plan m :=
  (List.finRange w).foldr (fun i body => if v.testBit i.val then .branch (p.pin i) body no
    else .branch (p.pin i) no body) yes

private def sequence (xs : List (Plan m)) : Plan m := xs.foldr Plan.seq pass
private def u32 (p : Ports n m bs cs) (off avail bound : Nat) (next : Nat → Nat → Plan m) : Plan m :=
  .uleb (fun j => getByte p (off+j)) avail bound next

private def bankDeltaWidth (p : Ports n m bs cs) (start stopAt : Nat) (next : Nat → Plan m) : Plan m :=
  let step := fun (i : Fin 5) (later : Plan m) =>
    let row := getByte p (start+i.val)
    if start+i.val≥stopAt then stop else
    let accepted := next (i.val+1)
    let nonzero := if i.val=0 then accepted else (List.finRange 7).foldr
      (fun j tail => .branch (row (j.castLE (by decide))) accepted tail) stop
    let last := if i.val=4 then (List.finRange 3).foldr
      (fun j tail => .branch (row ⟨4+j.val,by have := j.isLt; omega⟩) stop tail) nonzero else nonzero
    .branch (row 7) later last
  (List.finRange 5).foldr step stop

private def bankDelta (p : Ports n m bs cs) (slot : Fin 255) (off w : Nat) : Body m :=
  let input := args p.scratch
  let low := input.inside (Product.left 32 32)
  let high := input.inside (Product.right 32 32)
  (copy (age p.scratch slot) low).seq
    ((p.source.load high (fun i => if i.val/7<w then .pin (p.bytes (off+i.val/7) ⟨i.val%7,by omega⟩)
      else .literal false) (List.finRange 32)).seq (BatchAge.body input (work p.scratch) (computed p.scratch)))

private def literalPins (p : Ports n m bs cs) (off count : Nat) (j : Fin Width) : Source n :=
  if j.val=0 then .literal true else if j.val≤10 then .literal (count.testBit (j.val-1))
  else if (j.val-11)/8<count then .pin (p.bytes (off+(j.val-11)/8) ⟨(j.val-11)%8,by omega⟩) else .literal false

theorem literal_eq (p : Ports n m bs cs) (f : Frame n) (bytes : List UInt8)
    (enc : UlebSelect.Encoded p.bytes f bytes) (off count : Nat)
    (fits : count≤520) (room : off+count≤bytes.length) :
    (fun i => (literalPins p off count i).read f) = BankProgram.encodeValue 520 ((bytes.drop off).take count) := by
  have length : ((bytes.drop off).take count).length=count := by simp; omega
  funext j
  by_cases live : j.val=0
  · simp [literalPins,BankProgram.encodeValue,live,length,fits,Source.read]
  by_cases header : j.val≤10
  · simp [literalPins,BankProgram.encodeValue,live,header,length,Source.read]
  by_cases inBody : (j.val-11)/8<count
  · have atByte : off+(j.val-11)/8<bytes.length := by omega
    simp only [literalPins,live,header,if_false,inBody,if_true,Source.read,BankProgram.encodeValue,
      List.getElem?_take_of_lt inBody,List.getElem?_drop,List.getElem?_eq_getElem atByte,Option.getD_some]
    exact enc _ atByte _
  · simp [literalPins,BankProgram.encodeValue,live,header,inBody,Source.read,
      List.getElem?_take_eq_none (Nat.le_of_not_gt inBody)]

private def finishArg (p : Ports n m bs cs) (call : Nat → Layout 8 m → Plan m) (destId count nextPC : Nat) : Plan m :=
  (Plan.action ((set (pc p.scratch) nextPC).seq (set (dest p.scratch) (destId+1)))).seq
    (if destId+1=count then .word (routine p.scratch).pin 254 (fun id => call id (visit p.scratch)) else pass)

private def argument (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (bankStart count off stopAt destId argc : Nat) : Plan m :=
  if destOk : destId<15 then
    let dst := p.state.inside ((StoreFrame.store bs cs).register ⟨destId,destOk⟩)
    .word (getByte p off) count fun mode =>
      if mode=0 then
        u32 p (off+1) (stopAt-(off+1)) 520 fun len w =>
          let start := off+1+w
          if start+len>stopAt then stop else
          sequence [.action (fee (1+(len+7)/8) 0),.action (p.source.load dst (literalPins p start len) (List.finRange _)),
            finishArg p call destId argc (start+len)]
      else if room : mode-1<255 then
        let slot : Fin 255 := ⟨mode-1,room⟩
        bankDeltaWidth p (off+1) stopAt fun w =>
          (Plan.action (bankDelta p slot (off+1) w)).seq
            (.word (computed p.scratch).pin (min (cs-1) (2^32-1)) fun idx =>
              if atCell : idx<cs then .word (getByte p (bankStart+slot.val)) (bs-1) fun id =>
                if idOk : id<bs then
                  let bank := StoreFrame.bank (⟨id,idOk⟩ : Fin bs) cs
                  let cell := p.state.inside (bank.slots ⟨idx,atCell⟩)
                  .branch (p.state.pin bank.present) (.branch (cell.pin live)
                    (.word (rowSize cell.pin) 520 fun len =>
                      sequence [.action (fee (1+(len+7)/8) 0),.action (set (age p.scratch slot) idx),
                        .action (copy cell dst),finishArg p call destId argc (off+1+w)]) stop) stop
                else stop
              else stop)
      else stop
  else stop

private def header (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (arityStart routines off stopAt : Nat) : Plan m :=
  u32 p off (stopAt-off) 254 fun id w =>
    if id≥routines then stop else .word (getByte p (arityStart+id)) 15 fun count =>
      sequence [.action (fee 1 1),.action (set (routine p.scratch) id),.action (set (arity p.scratch) count),
        .action (set (dest p.scratch) 0),.action (set (pc p.scratch) (off+w)),
        if count=0 then call id (visit p.scratch) else pass]

private def bump (p : Layout 8 m) : Body m :=
  p.link ((List.finRange 8).foldr (fun i tail =>
    .branch i ((.literal i false : Body 8).seq tail) (.literal i true)) .skip)

private def replay (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (call : Nat → Layout 8 m → Plan m)
    (first routines : Nat) (fields : BatchFrame.Fields) : Plan m :=
  let arities := first+1+fields.sizeWidth
  let ids := arities+routines+fields.countWidth
  let payload := ids+fields.count
  let finish := payload+fields.size
  let one := fun i =>
    let off := payload+i
    equal (pc p.scratch) off
      (.word (arity p.scratch).pin 15 fun count => .word (dest p.scratch).pin count fun dst =>
        if dst=count then header p fee call arities routines off finish
        else argument p fee call ids fields.count off finish dst count) pass
  let reset := (List.finRange 255).foldr (fun i r => if i.val<fields.count then (set (age p.scratch i) 0).seq r else r) .skip
  let iteration := sequence [.action (fee ((4*fields.count+7)/8) 0),.action reset,.action (set (pc p.scratch) payload),
    .action (set (arity p.scratch) 0),.action (set (dest p.scratch) 0),sequence ((List.range fields.size).map one),
    equal (pc p.scratch) finish (.word (arity p.scratch).pin 15 fun a => equal (dest p.scratch) a pass stop) stop,
    .action (bump (visit p.scratch))]
  sequence [.action (fee ((routines+fields.count+7)/8) 0),.action (set (visit p.scratch) 0),
    .counted (getByte p first) iteration]

/-- The schedule is walked left-to-right on each visit. Its program
length fixes the number of stages; only hot byte offsets decode an
argument or a record. Arguments and callees mutate the persistent store
before the following record reads it. -/
def plan (p : Ports n m bs cs) (fee : Nat → Nat → Body m) (pc width : Nat)
    (call : Nat → Layout 8 m → Plan m) : Plan m :=
  let first := pc+2
  let available := width-2
  if available=0 then stop else
  u32 p (first+1) (available-1) available fun size sw =>
    if size=0 then stop else .word p.routines (min available 255) fun routines =>
      let atByte := 1+sw+routines
      if atByte>available then stop else
      u32 p (first+atByte) (available-atByte) (min available 255) fun count cw =>
        if atByte+cw+count+size=available then replay p fee call first routines ⟨size,sw,count,cw⟩ else stop

end RegScript.NanoBase.WalkBatch
