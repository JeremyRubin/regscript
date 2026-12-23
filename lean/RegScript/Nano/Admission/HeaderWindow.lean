import RegScript.Nano.Admission.SizedHeader

namespace RegScript.NanoBase.SizedHeader
open Std.Tactic.BVDecide ShaMessage SizedSha

/-- The release header value depends only on its six-byte window. -/
theorem bounded (wire : List Compute.Byte) :
    (Compute.readHeader (wire.take 6)).map Prod.fst = (Compute.readHeader wire).map Prod.fst := by
  let xs := wire.map fun b => literal (UInt8.ofFin b)
  let a : BVExpr.Assignment := .leaf ⟨0#1⟩
  have bytes : xs.map (fun x => (byte a x).toFin) = wire := by
    rw [show xs = wire.map (fun b => literal (UInt8.ofFin b)) from rfl,List.map_map]
    exact List.map_id _
  have full := HeaderFacts.expression_eq xs a
  have head := HeaderFacts.expression_eq (xs.take 6) a
  have input := congrArg (fun w => (Compute.readHeader w).map Prod.fst) (congrArg (List.take 6) bytes)
  rw [← List.map_take] at input
  exact (input.symm.trans head.symm).trans ((congrArg (fun e : BVExpr 45 => HeaderFacts.decode (e.eval a))
    (prefix_suffices xs)).trans (full.trans (congrArg (fun w => (Compute.readHeader w).map Prod.fst) bytes)))

private theorem pairResult {α β : Type} (fields : Option α) (parsed : Option (α × β))
    (n : Nat) (size : α → Nat) (same : fields = parsed.map Prod.fst)
    (value : ∀ hdr tail, fields = some hdr → parsed = some (hdr,tail) → n = size hdr) :
    fields.map (fun hdr => (hdr,n)) = (parsed.map Prod.fst).map (fun hdr => (hdr,size hdr)) := by
  cases parsed with
  | none => rw [same]; rfl
  | some p =>
    obtain ⟨h,t⟩ := p
    have bits : fields = some h := same
    have exactSize := value h t bits rfl
    rw [bits,exactSize]; rfl

theorem receipt_eq (xs : List ByteExpr) (len : Length) (a : BVExpr.Assignment) :
    let h := header xs len
    let wire := (xs.map fun x => (byte a x).toFin).take (len.eval a).toNat
    (HeaderFacts.decode (h.eval a)).map (fun hdr => (hdr,((cursor h).eval a).toNat)) =
      ((Compute.readHeader wire).map Prod.fst).map (fun hdr => (hdr,consumed hdr)) :=
  pairResult _ _ _ _ (header_eq xs len a) (fun hdr _ h info =>
    cursor_eq (header xs len) a hdr h (Compute.header_valid info).2.2.1)

end RegScript.NanoBase.SizedHeader
