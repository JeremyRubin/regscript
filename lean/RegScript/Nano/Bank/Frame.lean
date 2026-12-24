import RegScript.Nano.Encoding.UlebPacket
import RegScript.Nano.Circuit.Product
import RegScript.ReleaseControl

namespace RegScript.NanoBase.BankFrame
open Uleb Compile

/-! The bank frame has six metadata bytes and two fixed uint32 input
windows. The kind determines which window begins after the age escape.
One encoded token selects the id, age and cursor fields in the output. -/

private abbrev N := 48+(56+56)
private def M := Product.left 48 112
private def D := Product.right 48 112
private def A := Product.left 56 56
private def B := Product.right 56 56

private def row (r : Fin 6) (i : Fin 8) : Fin N := M.pin (wire r i)
private def words (h k a b flags tag : UInt8) : Fin 6 → UInt8 := fun r =>
  if r=0 then h else if r=1 then k else if r=2 then a else if r=3 then b else if r=4 then flags else tag

private def metadata (h k a b flags tag : UInt8) : Frame 48 :=
  pack (rows := 6) (width := 8) fun r i => (words h k a b flags tag r).toBitVec.getLsbD i.val

private def together (m : Frame 48) (a b : Frame 56) : Frame N := Product.pack m (Product.pack a b)

private theorem row_eq (h k a b flags tag : UInt8) (x y : Frame 56) (r : Fin 6) (i : Fin 8) :
    together (metadata h k a b flags tag) x y (row r i) =
      (words h k a b flags tag r).toBitVec.getLsbD i.val := by
  simp only [together,row,M,Product.pack_left]
  change view (metadata h k a b flags tag) r i = _
  rw [metadata,view_pack]

private def byte (f : Frame N) (r : Fin 6) : UInt8 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn (fun i : Fin 8 => f (row r i)))).cast (by simp)⟩

private theorem byte_eq (h k a b flags tag : UInt8) (x y : Frame 56) (r : Fin 6) :
    byte (together (metadata h k a b flags tag) x y) r = words h k a b flags tag r := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [byte,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,hi,dite_true,Option.getD_some,row_eq]

private def mark (tag : UInt8) : Body N :=
  M.link (lower (.set (5 : Fin 6) (.literal tag.toBitVec) : Program 6 8))

private theorem mark_eq (h k a b flags tag old : UInt8) (x y : Frame 56) :
    run (mark tag) (together (metadata h k a b flags old) x y) = some (together (metadata h k a b flags tag) x y) := by
  simp only [mark,M,together,Product.run_left,lower_correct,eval,metadata,view_pack,Option.map_some,Option.some.injEq]
  congr 2
  funext r i
  change (if r=5 then tag.toBitVec.getLsbD i.val else (words h k a b flags old r).toBitVec.getLsbD i.val) = _
  by_cases out : r = 5
  · subst r; rfl
  · have known : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by
      have bound := r.isLt
      simp only [Fin.ext_iff] at out ⊢
      change r.val ≠ 5 at out
      change r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 ∨ r.val=4
      omega
    rcases known with rfl|rfl|rfl|rfl|rfl <;> rfl

private def distance (extra : Bool) : Body N :=
  D.link ((if extra then B else A).link Packet.body)

private def action (extra age : Bool) : Body N :=
  let idTag : UInt8 := if extra then 1 else 0
  let ageRow : Fin 6 := if extra then 3 else 2
  let present : Fin 8 := if extra then 1 else 0
  let pick := if age then .branch (row 4 present)
    (select (byteBits (row ageRow)) 0 (fun v =>
      if 240 ≤ v ∧ v ≤ 247 then
        .branch (row 4 (if extra then 2 else 1)) (mark (6+idTag)) .reject
      else if v = 255 then .seq (distance extra) (mark (4+idTag))
      else mark (2+idTag))) .reject else mark idTag
  if extra then .branch (row 4 0) pick .reject else pick

def body : Body N :=
  .seq (select (byteBits (row 0)) 0 fun h => if h%16<15 then .skip else .reject)
    (select (byteBits (row 1)) 0 fun k => action (decide (160 ≤ k)) (decide (k/16=4 ∨ k=160 ∨ k=166)))

private def present : List UInt8 → UInt8
  | [] => 0
  | [_] => 1
  | [_,_] => 3
  | _::_::_::_ => 7

private def data (h k : UInt8) (bs : List UInt8) (tag : UInt8 := 0) :=
  metadata h k (bs.headD 0) (bs[1]?.getD 0) (present bs) tag

def inputFrame (h k : UInt8) (bs : List UInt8) : Frame N :=
  together (data h k bs) (Packet.inputFrame (bs.drop 1)) (Packet.inputFrame (bs.drop 2))

/-- The tagged result contains the complete bank atom and the cursor in
the bytes following its kind, including an escaped distance when present. -/
def output (f : Frame N) : ReleaseControl.Atom × Nat :=
  let dst := (byte f 0).toNat%16
  let kind := (byte f 1).toNat
  let a := byte f 2
  let b := byte f 3
  let packetA := Packet.output (A.get (D.get f))
  let packetB := Packet.output (B.get (D.get f))
  match (byte f 5).toNat with
  | 0 => (.bank dst kind (kind%16) none,0)
  | 1 => (.bank dst kind a.toNat none,1)
  | 2 => (.bank dst kind (kind%16) (some (.indexed a 0)),1)
  | 3 => (.bank dst kind a.toNat (some (.indexed b 0)),2)
  | 4 => (.bank dst kind (kind%16) (some (.indexed a packetA.1)),1+packetA.2)
  | 5 => (.bank dst kind a.toNat (some (.indexed b packetB.1)),2+packetB.2)
  | 6 => (.bank dst kind (kind%16) (some (.indexed a (Packet.firstByte (A.get (D.get f))).toNat)),2)
  | _ => (.bank dst kind a.toNat (some (.indexed b (Packet.firstByte (B.get (D.get f))).toNat)),3)

private def prefixFrame (h k : UInt8) (bs : List UInt8) : Option ReleaseControl.Frame :=
  (run body (inputFrame h k bs)).map fun f =>
    let (op,used) := output f
    .special op (bs.drop used)

private def taken (bs : List UInt8) :
    Option (Nat × Nat) := (ReleaseBatch.u32 bs).map fun p => (p.1,bs.length-p.2.length)

private theorem observe (h k a b flags tag : UInt8) (x y : Frame 56) :
    output (together (metadata h k a b flags tag) x y) =
      (match tag.toNat with
       | 0 => (.bank (h.toNat%16) k.toNat (k.toNat%16) none,0)
       | 1 => (.bank (h.toNat%16) k.toNat a.toNat none,1)
       | 2 => (.bank (h.toNat%16) k.toNat (k.toNat%16) (some (.indexed a 0)),1)
       | 3 => (.bank (h.toNat%16) k.toNat a.toNat (some (.indexed b 0)),2)
       | 4 => (.bank (h.toNat%16) k.toNat (k.toNat%16) (some (.indexed a (Packet.output x).1)),1+(Packet.output x).2)
       | 5 => (.bank (h.toNat%16) k.toNat a.toNat (some (.indexed b (Packet.output y).1)),2+(Packet.output y).2)
       | 6 => (.bank (h.toNat%16) k.toNat (k.toNat%16) (some (.indexed a (Packet.firstByte x).toNat)),2)
       | _ => (.bank (h.toNat%16) k.toNat a.toNat (some (.indexed b (Packet.firstByte y).toNat)),3)) := by
  simp only [output,byte_eq]
  change _ = _
  simp only [words,together,D,A,B,Product.right_get,Product.left_get]
  rfl

private theorem distance_eq (m : Frame 48) (x y : Frame 56) (extra : Bool) :
    run (distance extra) (together m x y) =
      if extra then (run Packet.body y).map (together m x) else (run Packet.body x).map (fun z => together m z y) := by
  cases extra <;> simp [distance,together,D,A,B,Product.run_right,Product.run_left,Function.comp_def] <;> rfl

private theorem entered (h k : UInt8) (bs : List UInt8) :
    run body (inputFrame h k bs) =
      if h.toNat%16 < 15 then run (action (decide (160 ≤ k.toNat)) (decide (k.toNat/16=4 ∨ k.toNat=160 ∨ k.toNat=166))) (inputFrame h k bs)
      else none := by
  have header (i : Fin 8) : inputFrame h k bs (row 0 i) = h.toBitVec.getLsbD i.val := by
    simp only [inputFrame,data,row_eq]; rfl
  have kind (i : Fin 8) : inputFrame h k bs (row 1 i) = k.toBitVec.getLsbD i.val := by
    simp only [inputFrame,data,row_eq]; rfl
  rw [body,run,select_byte _ _ _ header]
  split
  · simp only [run,Option.bind_some]; rw [select_byte _ _ _ kind]
  · rfl
private def trace (h k a b flags upperA upperB : UInt8) (extra age : Bool) (x y : Option (Nat × Nat)) :
    Option (ReleaseControl.Atom × Nat) := do
  let dst := h.toNat%16
  let kind := k.toNat
  if extra then
    guard (flags.toBitVec.getLsbD 0)
    if !age then return (.bank dst kind a.toNat none,1)
    guard (flags.toBitVec.getLsbD 1)
    if 240 ≤ b.toNat ∧ b.toNat ≤ 247 then
      guard (flags.toBitVec.getLsbD 2)
      return (.bank dst kind a.toNat (some (.indexed b upperB.toNat)),3)
    if b.toNat = 255 then
      let (v,w) ← y
      return (.bank dst kind a.toNat (some (.indexed b v)),2+w)
    return (.bank dst kind a.toNat (some (.indexed b 0)),2)
  if !age then return (.bank dst kind (kind%16) none,0)
  guard (flags.toBitVec.getLsbD 0)
  if 240 ≤ a.toNat ∧ a.toNat ≤ 247 then
    guard (flags.toBitVec.getLsbD 1)
    return (.bank dst kind (kind%16) (some (.indexed a upperA.toNat)),2)
  if a.toNat = 255 then
    let (v,w) ← x
    return (.bank dst kind (kind%16) (some (.indexed a v)),1+w)
  return (.bank dst kind (kind%16) (some (.indexed a 0)),1)

private theorem action_eq (h k a b flags : UInt8) (extra age : Bool) (x y : Frame 56) :
    (run (action extra age) (together (metadata h k a b flags 0) x y)).map output =
      trace h k a b flags (Packet.firstByte x) (Packet.firstByte y) extra age ((run Packet.body x).map Packet.output) ((run Packet.body y).map Packet.output) := by
  let f := together (metadata h k a b flags 0) x y
  have ap (i : Fin 8) : f (row 2 i) = a.toBitVec.getLsbD i.val := by dsimp only [f]; rw [row_eq]; rfl
  have bp (i : Fin 8) : f (row 3 i) = b.toBitVec.getLsbD i.val := by dsimp only [f]; rw [row_eq]; rfl
  have pa : f (row 4 0) = flags.toBitVec.getLsbD 0 := by dsimp only [f]; rw [row_eq]; rfl
  have pb : f (row 4 1) = flags.toBitVec.getLsbD 1 := by dsimp only [f]; rw [row_eq]; rfl
  have pc : f (row 4 2) = flags.toBitVec.getLsbD 2 := by dsimp only [f]; rw [row_eq]; rfl
  change (run (action extra age) f).map output = _
  cases extra <;> cases age <;> simp only [action,trace,run,pa,pb,if_false,if_true,Bool.not_false,Bool.not_true,
     Bool.false_eq_true,guard,bind,pure]
  all_goals try (cases ea : flags.toBitVec.getLsbD 0 <;> simp only [if_true,Bool.false_eq_true,if_false,
    Option.bind_some,failure,Option.bind_none,Option.map_none])
  all_goals try (cases eb : flags.toBitVec.getLsbD 1 <;> simp only [if_true,Bool.false_eq_true,if_false,
    Option.bind_some,Option.bind_none,Option.map_none])
  all_goals try (rw [select_byte _ _ _ ap])
  all_goals try (rw [select_byte _ _ _ bp])
  all_goals first | (simp only [f,mark_eq,Option.map_some,observe]; rfl) | skip
  all_goals split
  all_goals try (cases ec : flags.toBitVec.getLsbD 2 <;>
    simp only [run,pb,pc,ec,Bool.false_eq_true,if_true,if_false,Option.bind_none,Option.bind_some,
      Option.map_none] <;>
    simp_all only [f,row_eq,words,if_true,mark_eq,Option.map_some,observe] <;> rfl)
  all_goals split
  all_goals simp_all only [if_true,run,f,distance_eq,Option.bind_map,Function.comp_def]
  all_goals first | (simp only [mark_eq,Option.map_some,observe]; rfl) | skip
  all_goals cases hx : run Packet.body x <;> cases hy : run Packet.body y <;>
    simp only [Bool.false_eq_true,if_false,Option.map_none,Option.map_some,Option.bind_some,Option.bind_none,mark_eq,observe] <;> rfl

private def modeled (h k : UInt8) (bs : List UInt8) := do
  guard (h.toNat%16 < 15)
  let tok ← trace h k (bs.headD 0) (bs[1]?.getD 0) (present bs)
    ((bs.drop 1).headD 0) ((bs.drop 2).headD 0) (decide (160 ≤ k.toNat))
    (decide (k.toNat/16=4 ∨ k.toNat=160 ∨ k.toNat=166)) (taken (bs.drop 1)) (taken (bs.drop 2))
  return ReleaseControl.Frame.special tok.1 (bs.drop tok.2)

private theorem read_model (h k : UInt8) (bs : List UInt8) : prefixFrame h k bs = modeled h k bs := by
  rw [prefixFrame,← Function.comp_def (f := fun p : ReleaseControl.Atom × Nat => ReleaseControl.Frame.special p.1 (bs.drop p.2))
    (g := output),← Option.map_map,entered]
  by_cases valid : h.toNat%16 < 15
  · simp only [valid,if_true,inputFrame,data,action_eq,Packet.firstByte_eq,Packet.source_cursor,modeled,taken,guard,pure,bind,Option.bind_some]
    cases trace h k (bs.headD 0) (bs[1]?.getD 0) (present bs)
      ((bs.drop 1).headD 0) ((bs.drop 2).headD 0) (decide (160 ≤ k.toNat))
      (decide (k.toNat/16=4 ∨ k.toNat=160 ∨ k.toNat=166))
      ((ReleaseBatch.u32 (bs.drop 1)).map fun p => (p.1,(bs.drop 1).length-p.2.length))
      ((ReleaseBatch.u32 (bs.drop 2)).map fun p => (p.1,(bs.drop 2).length-p.2.length)) <;> rfl
  · simp [modeled,valid,guard,failure]

private theorem skipped (bs rest : List UInt8) (v : Nat) (h : ReleaseBatch.u32 bs = some (v,rest)) :
    bs.drop (bs.length-rest.length) = rest := by
  obtain ⟨pre,rfl⟩ := ReleaseBatch.u32_suffix h
  simp

/-- The cursor escape contributes two separately framed canonical
words. The first selects a cursor of this bank, the second updates it. -/
private def finish (bindings : List UInt8) : ReleaseControl.Frame → Option ReleaseControl.Frame
  | .special (.bank dst kind id (some (.indexed b n))) rest => do
    if b = 0xf8 then
      let (selector,bs) ← Packet.read rest
      let (argument,bs) ← Packet.read bs
      guard (selector ≠ 0 ∧ bindings[(selector-1)/2]? = some id.toUInt8)
      return .special (.bank dst kind id (some (.cursor selector argument))) bs
    return .special (.bank dst kind id (some (.indexed b n))) rest
  | fr => some fr

def read (bindings : List UInt8) (h k : UInt8) (bs : List UInt8) :=
  (prefixFrame h k bs).bind (finish bindings)

set_option linter.unusedSimpArgs false in
theorem read_eq (bindings : List UInt8) (h k : UInt8) (bs : List UInt8) :
    read bindings h k bs = ReleaseControl.bankFrame bindings (h.toNat%16) k.toNat bs := by
  rw [read,read_model]
  by_cases dst : h.toNat%16 < 15
  · by_cases ext : 160 ≤ k.toNat <;> by_cases age : k.toNat/16=4 ∨ k.toNat=160 ∨ k.toNat=166
    all_goals cases bs
    all_goals try (rename_i a tail; cases tail)
    all_goals try (rename_i b rest; cases rest)
    all_goals
      simp [modeled,ReleaseControl.bankFrame,ReleaseControl.bankBody,trace,taken,dst,ext,age,present,
        guard,failure,finish,Packet.read_eq,← UInt8.toNat_inj,show ReleaseBatch.u32 [] = none by rfl]
    all_goals
      split <;> try rfl
    all_goals
      try split <;> try omega
    all_goals
      try simp_all only [finish,Packet.read_eq,pure,bind,←UInt8.toNat_inj,UInt8.reduceToNat,
        Option.bind_some,Option.bind_none,guard,failure,show ReleaseBatch.u32 [] = none by rfl,List.drop_succ_cons,List.drop_zero,if_false,if_true]
    all_goals
      try split <;> try omega
    all_goals
      try simp_all only [finish,Packet.read_eq,pure,bind,←UInt8.toNat_inj,UInt8.reduceToNat,
        Option.bind_some,Option.bind_none,guard,failure,show ReleaseBatch.u32 [] = none by rfl,List.drop_succ_cons,List.drop_zero,if_false,if_true]
    all_goals
      generalize val : ReleaseBatch.u32 _ = p
      cases p with
      | none => rfl
      | some pair =>
        obtain ⟨v,endBs⟩ := pair
        have keep := skipped _ _ _ val
        try simp only [List.length_cons,List.length_nil,Nat.zero_add] at keep
        simp [Nat.add_comm 1,Nat.add_comm 2,List.drop_succ_cons,keep,failure,finish,←UInt8.toNat_inj, *]
  · simp [modeled,ReleaseControl.bankFrame,dst,guard,failure]

private def packed (bindings : List UInt8) (h k : UInt8) (rest : List UInt8) :=
  ReleaseControl.bankFrame bindings (h.toNat%16) k.toNat rest Packet.read

@[csimp] theorem read_packed : read = packed := by
  funext bindings h k rest
  simp only [read_eq,packed,Packet.read_eq]

#guard (run body (inputFrame 0xb0 0x40 [0xf0,0,7])).map (fun f => (output f).2) == some 2
#guard (run body (inputFrame 0xb0 0xa0 [8,0xf7,255,7])).map (fun f => (output f).2) == some 3
#guard (run body (inputFrame 0xb0 0x40 [0xf0])).isNone
#guard (run body (inputFrame 0xb0 0xa0 [8,0xf7])).isNone
#guard (run body (inputFrame 0xb0 0x40 [255,128,1,7])).map (fun f => (output f).2) == some 3
#guard (run body (inputFrame 0xb0 0xa0 [8,255,128,1,7])).map (fun f => (output f).2) == some 4
#guard (run body (inputFrame 0xbf 0xa2 [8])).isNone
#guard (run body (inputFrame 0xb0 0xa0 [8,255,128,0])).isNone

end RegScript.NanoBase.BankFrame
