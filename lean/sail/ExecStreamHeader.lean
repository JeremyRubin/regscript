import ExecStreamFields

/-! Decode the width and inline count and initialize the four bytes
  used later to select the digest or continuation call. -/
namespace RegScript.RV64.SailProof.ExtensionOp.Stream

open Verifier

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WalkBatch.Extended Extensions StreamingSha

variable {domain : Nat → Prop} {v w t u : Registers} {s : Cpu} {m a c : RAM}
  {text : List Nat} {pc p len start byte fuel site pos off : Nat}
  {bs rest xs : Bytes} {x y z b : UInt8} {f : Fields}
  {width_ count : Nat} {framed : Bool}

structure Metadata (v : Registers) (a : RAM) (mode width count : Nat) (framed : Bool) : Prop where
  modeByte : Field v a 1236 mode
  output : Field v a 1237 width
  entries : Field v a 1238 count
  framing : Field v a 1239 framed.toNat

def Parsed (text : List Nat) (domain : Nat → Prop) (s : Cpu) (v : Registers)
    (pc p len start : Nat) (m : RAM) (bs : Bytes) (f : Fields) :=
  ∃ n w a, Cursor domain v w pc p len a m bs ∧
    Metadata v a (flag f) f.width f.count f.framed ∧ w 10 = f.count ∧
    Link.AtPC text domain s n (start+213) w a

theorem Cursor.finish (h : Cursor domain v w pc p len a m bs)
    (code : WalkBatch.Extended.Stream (loadLinked text 0) start byte)
    (image : Link.Image text)
    (hit : Link.AtPC text domain s fuel (start+41) w a)
    (fields : Metadata v a (flag f) f.width f.count f.framed) (size : w 10 = f.count) :
    Parsed text domain s v pc p len start m bs f := by
  have step := code.mode w
  rw [h.execute, if_pos rfl] at step
  exact ⟨_, w, a, h, fields, size, hit.then_tail image (by decide) step⟩

private def initialBytes (v : Registers) (x : UInt8) (m : RAM) :=
  let a := storeLE m 1 (base v+1236) 160
  let a := storeLE a 1 (base v+1237) (x.toNat%32+1)
  let a := storeLE a 1 (base v+1238) (x.toNat/32)
  storeLE a 1 (base v+1239) 0

private theorem initialBytes.meta :
    Metadata v (initialBytes v x a) 160 (x.toNat%32+1) (x.toNat/32) false := by
  have := x.toNat_lt
  constructor <;> unfold Field initialBytes
  · iterate 3 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by decide)
  · iterate 2 rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by change x.toNat%32+1 < 256; omega)
  · rw [read_disjoint _ _ _ _ _ _ (by omega)]
    exact read_store _ _ _ _ (by change x.toNat/32 < 256; omega)
  · exact read_store _ _ _ _ (by decide)

theorem Cursor.headerFields (h : Cursor domain v w pc p len a m (x::bs))
    (code : WalkBatch.Extended.Stream (loadLinked text 0) start byte)
    (leaf : Link.Leaf text byte rsByteBytes)
    (hit : Link.AtPC text domain s fuel (start+26) w a) :
    ∃ n t c, Cursor domain v t pc p len c m bs ∧
      Metadata v c 160 (x.toNat%32+1) (x.toNat/32) false ∧ t 10 = x.toNat/32 ∧
      Link.AtPC text domain s n (if x.toNat/32 = 0 then start+171 else start+41) t c := by
  obtain ⟨n, u, r, read, field, _, first⟩ := h.read code.header leaf hit (by decide) (by decide)
  have keep (op : Alu) : Cursor domain v (initialRegs op u x.toNat) pc p len r m bs := by
    unfold initialRegs
    iterate 5 refine Cursor.temp ?_ _ _ (.inl rfl)
    exact read
  have eq : rv.right x.toNat 5 = x.toNat/32 := Nat.shiftRight_eq_div_pow _ 5
  have data : rv.byte (width rv x.toNat) = x.toNat%32+1 ∧
      rv.byte (rv.right x.toNat 5) = x.toNat/32 :=
    (show ∀ i : Fin 256, rv.byte (width rv i.val) = i.val%32+1 ∧
      rv.byte (rv.right i.val 5) = i.val/32 by decide +kernel) x.toFin
  refine ⟨n+10, initialRegs rv u x.toNat, initialBytes v x r, ?_, initialBytes.meta, eq, ?_⟩
  · exact ((((keep rv).store _ (by decide) (by decide)).store _
      (by decide) (by decide)).store _ (by decide) (by decide)).store _ (by decide) (by decide)
  apply first.then_segment leaf.toImage (by decide)
  rw [code.fields, read.addr (pos := 1240) (by decide), read.addr (pos := 1236) (by decide),
    read.addr (pos := 1237) (by decide), read.addr (pos := 1238) (by decide),
    read.addr (pos := 1239) (by decide)]
  refine Link.Reaches.load (read.local (by decide)) field ?_
  dsimp only
  rw [data.1, data.2, eq]
  iterate 4 refine Link.Reaches.store rfl ?_
  split <;> exact Link.Reaches.tail _ _ _ _

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ExtensionOp.Stream
