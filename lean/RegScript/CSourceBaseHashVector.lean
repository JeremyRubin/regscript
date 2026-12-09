import RegScript.CSourceBaseValueSegments
import RegScript.CSourceBaseValueBounds
import RegScript.CSourceDigest

namespace RegScript.CSource.HashExec
open VM MixedExec

inductive Handler where | vector | path | chain
  deriving DecidableEq

private def handlerName : Handler → String
  | .vector => "hash_vector" | .path => "path" | .chain => "chain"

private def switchLines (t : List (String × Nat × Handler)) := [
  "_Bool rs_hash_op(Machine *m, Reader *r, unsigned int op, unsigned int dst) {",
  "    switch (op) {"] ++ t.flatMap (fun (name,_,h) => ["      case " ++ name ++ ":",
    "        return " ++ handlerName h ++ "(m, r, dst);"]) ++ ["      default:", "        return 0;", "    }", "}"]

private def dispatch : {t : List (String × Nat × Handler) // (cHandlerLines! "hash.c" "rs_hash_op") = switchLines t} :=
  ⟨[("OP_HASH", cEnumValue! "OP_HASH", .vector), ("OP_PATH", cEnumValue! "OP_PATH", .path),
    ("OP_CHAIN", cEnumValue! "OP_CHAIN", .chain)], by decide +kernel⟩

def route (op : Nat) := (dispatch.val.find? fun entry => entry.2.1 == op).map fun entry => entry.2.2

theorem route_eq (op : Fin 16) : route op = match op.val with
    | 1 => some .vector | 7 => some .path | 14 => some .chain | _ => none := by
  revert op; decide +kernel

private def totalLines (init : Nat) := [
  "static size_t total_length(const RsSpan *parts, size_t count) {", "    size_t n = " ++ toString init ++ ";",
  "    for (size_t i = 0; i < count; ++i)", "        n += parts[i].len;", "    return n;", "}"]

private def totalBody : {n : Nat // (cHandlerLines! "hash.c" "total_length") = totalLines n ∧ n = 0} :=
  ⟨0, by decide +kernel⟩

def totalLength (abi : Charge.SizeABI) (parts : List Bytes) :=
  totalBody.val + Segments.totalLength abi parts

theorem totalLength_eq (abi : Charge.SizeABI) (parts : List Bytes) (n : parts.length ≤ 64)
    (v : ∀ b ∈ parts, b.length ≤ 520) : totalLength abi parts = parts.flatten.length := by
  simp [totalLength, totalBody, Segments.totalLength_eq abi parts n v]

private def workLines (w : Nat) := [
  "static size_t vector_work(size_t length, size_t parts) {",
  "    return blocks(length) + units(parts, " ++ toString w ++ ");", "}"]

private def workBody : {w : Nat // (cHandlerLines! "hash.c" "vector_work") = workLines w} :=
  ⟨8, by decide +kernel⟩

private def vectorLines (cap : Nat) := [
  "static _Bool hash_vector(Machine *m, Reader *r, unsigned int dst) {", "    uint8_t width, out[32];",
  "    RsSpan parts[64];", "    size_t count;",
  "    if (!rs_byte(r, &width) || width == 0 || width > 32 || !rs_segments(m, r, parts, &count))",
  "        return 0;", "    size_t length = total_length(parts, count);",
  "    if (length > " ++ toString cap ++ " || !debit(m, vector_work(length, count)) || !digest(m, RS_SHA256, parts, count, out))",
  "        return 0;", "    ++m->result.hash_calls;", "    m->result.hash_blocks += (uint32_t)blocks(length);",
  "    return rs_write_value(m, dst, (RsSpan){out, width});", "}"]

private def vectorBody : {cap : Nat // (cHandlerLines! "hash.c" "hash_vector") = vectorLines cap} :=
  ⟨1024, by decide +kernel⟩

def digestN (ctx : Context) (parts : List Bytes) (width : Nat) : Option Bytes :=
  (Digest.call ctx .sha256 parts).map (List.take width)

theorem digestN_eq (ctx : Context) (parts : List Bytes) (width : Nat) :
    digestN ctx parts width = hashN ctx width parts.flatten := by
  unfold digestN
  rw [Digest.call_eq]
  by_cases size : (ctx.sha256 parts.flatten).length = 32 <;>
    simp [hashN, Digest.Algorithm.run, Digest.Algorithm.width, size, guard, failure]

def vector (e : Env σ) (s : State σ) (ord : Option UInt8) (dst : Nat) : Option (State σ) := do
  let (width, code) ← Reader.byte? e.program s.code
  guard (1 ≤ width.toNat ∧ width.toNat ≤ 32)
  let (parts, done) ← Segments.call e {s with code} ord
  let n := totalLength e.abi parts
  guard (n ≤ vectorBody.val)
  let paid ← BaseValue.pay done (Digest.blocks e.abi n + Charge.spanUnits e.abi parts.length workBody.val)
  let out ← digestN e.ctx parts width.toNat
  BaseValue.put e paid done.code dst out

theorem vector_eq (e : Env σ) (s : State σ) (ord : Option UInt8) (header width count : UInt8)
    (sels : Bytes) (family : header.toNat / 16 = 1) (tail : Bytes) {sizeMax budget : Nat}
    (good : Valid e s sizeMax budget) (small : budget < 2^32) (size : sels.length = count.toNat)
    (wire : s.code.unread e.program = width :: count :: sels ++ tail) :
    Option.Rel (fun next vm => next.code.unread e.program = tail ∧ Valid e next sizeMax budget ∧
      view e next = vm) (vector e s ord (header.toNat % 16))
      (base e.ctx (ord.map UInt8.toNat) header (width :: count :: sels) (view e s)) := by
  obtain ⟨read, live, rest⟩ := BaseValue.advance good.1 wire
  let next := {s with code := s.code.skip 1}
  have fresh : Valid e next sizeMax budget := ⟨live,good.2⟩
  have same : view e next = view e s := rfl
  have segment := Segments.call_eq e next ord count sels tail fresh small size rest
  rw [same] at segment
  simp only [vector, read, base, family, bind, Option.bind_some, Bool.and_eq_true, decide_eq_true_eq]
  by_cases widths : 1 ≤ width.toNat ∧ width.toNat ≤ 32
  · simp only [guard, if_pos widths, pure, Option.bind_some]
    change Option.Rel _ ((Segments.call e next ord).bind _) _
    cases left : Segments.call e next ord <;> rw [left] at segment
    all_goals
      cases right : VM.segments (view e s) (ord.map UInt8.toNat) count sels <;> rw [right] at segment
      all_goals cases segment
    case none.none.none => exact .none
    case some.some.some phys logical rel =>
      obtain ⟨parts,st⟩ := phys
      obtain ⟨vs,m⟩ := logical
      obtain ⟨rfl, suffix, _, owned, rfl⟩ := rel
      have cap := Segments.bounds e s ord count sels good right
      dsimp (config := {instances := true}) only [Option.bind_some, vectorBody, workBody]
      rw [totalLength_eq e.abi parts cap.1 cap.2]
      by_cases enough : parts.flatten.length ≤ 1024
      · have db : Digest.blocks e.abi parts.flatten.length = VM.blocks parts.flatten.length :=
          Digest.blocks_eq _ _ enough
        simp only [if_pos enough, Option.bind_some, db,
          Charge.spanUnits_eq _ _ (Nat.le_trans cap.1 (by decide : 64 ≤ 520)), digestN_eq]
        have paid := BaseValue.pay_eq e st (VM.blocks parts.flatten.length + units parts.length) owned small
        cases debit : BaseValue.pay st (VM.blocks parts.flatten.length + units parts.length) <;> rw [debit] at paid
        all_goals
          cases vm : (view e st).debit (VM.blocks parts.flatten.length + units parts.length) <;> rw [vm] at paid
          all_goals cases paid
        case none.none.none => exact .none
        case some.some.some n m agrees =>
          obtain ⟨_, valid, rfl⟩ := agrees
          cases hash : hashN e.ctx width.toNat parts.flatten with
          | none => exact .none
          | some out => exact BaseValue.put_eq e _ _ _ _ valid owned.1 suffix
      · simp only [if_neg enough]; exact .none
  · simp [guard, widths, failure]

theorem vector_len {e : Env σ} {s next : State σ} {ord : Option UInt8} {dst : Nat}
    (done : vector e s ord dst = some next) : next.code.len = s.code.len := by
  simp only [vector, bind, Option.bind_eq_some_iff, Prod.exists] at done
  obtain ⟨_, _, byte, _, _, _, _, read, _, _, _, _, _, _, written⟩ := done
  exact (BaseValue.put_len written).trans ((Segments.call_len read).trans (BaseValue.byte_len byte))

end RegScript.CSource.HashExec
