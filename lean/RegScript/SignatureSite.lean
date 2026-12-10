import RegScript.Wire

namespace RegScript.VM
open Wire (Instr)

/-- The original leaf and the ordinals of its enclosing loops identify an
executing instruction even when two iterations execute the same byte offset. -/
structure ExecFrame where
  code : List Instr
  byteLength : Nat
  ordinals : List Nat := []

abbrev ExecFrame.start (wire : Bytes) (code : List Instr) : ExecFrame :=
  ⟨code, wire.length, []⟩

abbrev ExecFrame.enter (frame : ExecFrame) (ordinal : Nat) : ExecFrame :=
  { frame with ordinals := ordinal :: frame.ordinals }

/-- Expanded width and, if present, the selected instruction's relative index. -/
structure SiteLayout where
  width : Nat
  index : Option Nat

def SiteLayout.append (a b : SiteLayout) : SiteLayout :=
  ⟨a.width + b.width, a.index.orElse (fun _ => b.index.map (a.width + ·))⟩

mutual
  def codeLayout (target : Nat) (ordinals : List Nat) (code : List Instr) : SiteLayout :=
    match code with
    | [] => ⟨0, none⟩
    | i :: rest => (instrLayout target ordinals i).append (codeLayout target ordinals rest)

  def instrLayout (target : Nat) (ordinals : List Nat) (i : Instr) : SiteLayout :=
    match i with
    | .op offset _ _ => ⟨1, if offset = target then some 0 else none⟩
    | .branch _ yes no =>
      (SiteLayout.mk 1 none).append ((codeLayout target ordinals yes).append (codeLayout target ordinals no))
    | .loop count _ body =>
      let inner := codeLayout target ordinals.tail body
      ⟨(count.toNat + 1) * inner.width, do
        let index ← inner.index
        let ordinal ← ordinals.head?
        return ordinal * inner.width + index⟩
end

/-- Scan both arms of IF and count each encoded loop body once. REPEAT takes
no index of its own. Enclosing ordinals are consumed from outermost to innermost. -/
def ExecFrame.siteAt (frame : ExecFrame) (offset : Nat) : Option Nat :=
  (codeLayout offset frame.ordinals.reverse frame.code).index

end RegScript.VM
