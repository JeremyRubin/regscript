import ExecBankShadow

/-! The pushing arms have two inlined register paths.
  Their temporary registers differ, but they write the same span. -/
namespace RegScript.RV64.SailProof.BankOp

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {text : List Nat} {domain : Nat → Prop} {m : RAM} {s : Cpu} {v w : Registers}
  {start pc fuel pool id reg workspace width len p : Nat} {front : Bool}

def span (v : Registers) (m : RAM) (p len : Nat) :=
  storeLE (storeLE m 8 (base v+8) p) 8 (base v+16) len

theorem span.keep {k : Nat} (away : k < base v+8 ∨ base v+24 ≤ k) :
    span v m p len k = m k :=
  (store_outside _ _ _ _ _ (by omega)).trans (store_outside _ _ _ _ _ (by omega))

theorem span.fields (ptr : p < 2^64) (size : len < 2^64) :
    readLE (span v m p len) 8 (base v+8) = p ∧ readLE (span v m p len) 8 (base v+16) = len :=
  ⟨(read_same _ _ (fun k lo hi => store_outside _ _ _ _ k (by omega))).trans
    (read_store _ _ _ _ ptr), read_store _ _ _ _ size⟩

inductive LoadSite where
  | push
  | front
  | replace

namespace LoadSite

def inlineSite (front : Bool) := if front then LoadSite.front else .push

def idx : LoadSite → Nat | .replace => 11 | _ => 13
def hdr : LoadSite → Nat | .front => 11 | _ => 12
def pointer : LoadSite → Nat | .push => 12 | _ => 11
def size : LoadSite → Nat | .push => 15 | _ => 12
def widthReg : LoadSite → Nat | .push => 16 | _ => 15

def header (site : LoadSite) (op : Alu) (w : Registers) (ws : Nat) :=
  put (put w 14 ws) site.hdr (op.plus ws 2047)

def index (site : LoadSite) (op : Alu) (w : Registers) (width : Nat) :=
  let t := put w site.widthReg (op.signed 32 width)
  let t := put t site.hdr (op.left (t site.idx) 32)
  let t := put t site.hdr (op.right (t site.hdr) 31)
  put t site.hdr (op.plus (t 14) (t site.hdr))

def payload (site : LoadSite) (op : Alu) (w : Registers) (len : Nat) :=
  let t := put w site.size len
  let t := put t site.pointer (op.mul (t site.widthReg) (t site.idx))
  let t := put t site.pointer (op.left (t site.pointer) 32)
  let t := put t site.pointer (op.right (t site.pointer) 32)
  let t := put t site.pointer (op.plus (t 14) (t site.pointer))
  let t := put t site.pointer (op.plus (t site.pointer) 2047)
  put t site.pointer (op.plus (t site.pointer) 1033)

def read (site : LoadSite) (op : Alu) (w : Registers) (inside external : Nat) : Trace :=
  .read 8 (op.plus (w 10) 0) fun ws =>
    let t := site.header op w ws
    .read 4 (op.plus (t site.hdr) 1029) fun width =>
      let u := site.index op t width
      .read 2 (op.plus (u site.hdr) 1036) fun len =>
        let a := site.payload op u len
        if a site.widthReg ≥ a site.size then .tail (address inside) a
        else .tail (address external) a

end LoadSite

def ptrReg (front : Bool) := if front then 11 else 12
def sizeReg (front : Bool) := if front then 12 else 15

def inlineShadow (op : Alu) (front : Bool) (w : Registers) (shadow : Nat) :=
  let t := put (put w (ptrReg front) shadow) 13 (op.left (w 13) 32)
  let t := put t (if front then 12 else 14) (op.right (t 13) 29)
  let t := put t (if front then 14 else 15) (op.right (t 13) 23)
  let t := put t 14 (op.plus (t (if front then 14 else 15)) (t (if front then 12 else 14)))
  let t := put t 13 (op.right (t 13) 31)
  put t 13 (op.plus (t (ptrReg front)) (t 13))

structure ResidentCode (code : List Insn) (start : Nat) : Prop where
  shadow : ∀ (front : Bool) op w, runSegment code op 11 (start + if front then 157 else 135) w =
    .read 8 (op.plus (w 8) 1864) fun shadow =>
      let t := inlineShadow op front w shadow
      .read 2 (op.plus (t 13) 0) fun len =>
        .tail (address (start + if front then 371 else 215))
          (shadowValue op (ptrReg front) 14 (sizeReg front) t len)
  cell : ∀ (front : Bool) op w, runSegment code op 14 (start + if front then 348 else 188) w =
    (LoadSite.inlineSite front).read op w (start + if front then 371 else 215)
      (start + if front then 362 else 202)
  publish : ∀ (front : Bool) op w, runSegment code op 2 (start + if front then 371 else 215) w =
    .write 8 (op.plus (w 2) 8) (w (ptrReg front))
      (.write 8 (op.plus (w 2) 16) (w (sizeReg front))
        (.tail (address (start + if front then 373 else 217)) w))

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.BankOp
