import RegScript.CSourceBaseHashPathBody
import RegScript.CSourceBaseHashPathSpec

namespace RegScript.CSource.HashExec
open VM MixedExec PolicyExec

/-- The physical prefix and index remain borrowed while the three control
bytes are consumed. The destination can alias either input register. -/
def path (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) :=
  inputs e s ord true fun pre ix next => do
    let index ← readInteger (ix.bytes next.cells.memory)
    let (mode,r) ← next.code.byte? e.program
    let (packed,r) ← r.byte? e.program
    let (sel,r) ← r.byte? e.program
    PathBody.body e {next with code := r} ord dst pre index mode packed sel

theorem path_eq (e : Env σ) (s : State σ) (ord : Option UInt8)
    (header p i mode packed sel : UInt8) (family : header.toNat / 16 = 7)
    (tail : Bytes) {sizeMax budget : Nat} (good : Valid e s sizeMax budget) (small : budget < 2^32)
    (wire : s.code.unread e.program = p :: i :: mode :: packed :: sel :: tail) :
    Option.Rel (Post e tail sizeMax budget) (path e s ord (header.toNat % 16))
      (VM.base e.ctx 0 (ord.map UInt8.toNat) header [p,i,mode,packed,sel] (view e s)) := by
  simp only [VM.base, family, PathBody.path_spec e.abi]
  apply inputs_eq e s ord true p i (mode :: packed :: sel :: tail) good wire
  intro r pre ix preBytes ixBytes endCode ready valid _ eqPre eqIx _ _ _
  obtain ⟨m,live,rest⟩ := BaseValue.advance ready.1 endCode
  obtain ⟨p,live,rest⟩ := BaseValue.advance live rest
  obtain ⟨n,live,rest⟩ := BaseValue.advance live rest
  dsimp only
  rw [eqIx]
  cases index : readInteger ixBytes with
  | none => exact .none
  | some value =>
    simp only [bind, Option.bind_some, m, p, n]
    have ok : Valid e {s with code := ((r.skip 1).skip 1).skip 1} sizeMax budget := ⟨live, ready.2⟩
    have h := PathBody.body_eq e {s with code := ((r.skip 1).skip 1).skip 1} ord (header.toNat % 16) pre value mode packed sel valid ok small
    change Option.Rel (Post e ((((r.skip 1).skip 1).skip 1).unread e.program) _ _) _
      (PathBody.reference _ _ (view e s) _ _ (pre.bytes s.cells.memory) _ _ _ _) at h
    rwa [rest, eqPre] at h

theorem path_len {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : path e s ord dst = some next) : next.code.len = s.code.len := by
  apply congrArg Span.len
  have preserved : KeepsSpan s (path e s ord dst) := by
    apply keepsInputs
    intro pre ix t output ran
    simp only [bind, Option.bind_eq_some_iff, Prod.exists] at ran
    obtain ⟨index, _, m, r, readM, p, r', readP, n, r'', readN, body⟩ := ran
    exact (PathBody.keepsBody e {t with code := r''} ord dst pre index m p n output body).trans
      ((Literal.byteSpan readN).trans ((Literal.byteSpan readP).trans (Literal.byteSpan readM)))
  exact preserved next done

end RegScript.CSource.HashExec
