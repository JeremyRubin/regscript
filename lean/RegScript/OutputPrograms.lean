import RegScript.WordPrograms

/-! Paged output. The destination owner is installed before checking
a match source. Clip each copy against the pages touched by the copy.
A visitor sees all bytes written since the start of the current page. -/
namespace RegScript.RestrictedC

structure DestinationProgram where
  boundary : Nat

def destinationProgram : DestinationProgram := ⟨0⟩

def DestinationProgram.install (p : DestinationProgram) (page pos : Nat)
    (slot : Nat → Nat) (owners : Nat → Option Nat) (s : Nat) :=
  if pos % page = p.boundary ∧ slot (pos / page) = s then some (pos / page)
  else owners s

def DestinationProgram.address (p : DestinationProgram) (page pos current : Nat)
    (slot : Nat → Nat) :=
  let base := if pos % page = p.boundary then slot (pos / page) * page else current
  base + pos % page

structure AdvanceProgram where
  maskBias : Nat
  boundary : Nat

def advanceProgram : AdvanceProgram := ⟨1, 0⟩

def AdvanceProgram.start (p : AdvanceProgram) (page : Nat) (pos : UInt32) :=
  (pos &&& ~~~(page.toUInt32 - p.maskBias.toUInt32)).toNat

def AdvanceProgram.visit (p : AdvanceProgram) (page : Nat) (pos : UInt32)
    (n size : Nat) (enabled : Bool) : Option (Nat × Nat) :=
  let start := p.start page pos
  let stop := pos.toNat + n
  if enabled && (stop % page == p.boundary || stop == size) then some (start, stop - start)
  else none

inductive FragmentEnd where
  | destination
  | source

def FragmentEnd.pos (side : FragmentEnd) (pos distance : Nat) :=
  match side with
  | .destination => pos
  | .source => pos - distance

def FragmentEnd.clip (side : FragmentEnd) (page pos distance n : Nat) :=
  smallerProgram.eval n (page - (side.pos pos distance) % page)

def FragmentEnd.text : FragmentEnd → String
  | .destination => "out->pos"
  | .source => "source"

def FragmentEnd.room (side : FragmentEnd) := s!"PAGE - {side.text} % PAGE"

def literalEnd : FragmentEnd := .destination

structure PagedMatchProgram where
  owner : FragmentEnd
  recordFrom : FragmentEnd
  recordTo : FragmentEnd
  first : FragmentEnd
  second : FragmentEnd

def pagedMatch : PagedMatchProgram := ⟨.source, .source, .destination, .destination, .source⟩

def PagedMatchProgram.length (p : PagedMatchProgram) (page pos distance n : Nat) :=
  p.second.clip page pos distance (p.first.clip page pos distance n)

def PagedMatchProgram.check (p : PagedMatchProgram) (page pos distance : Nat)
    (slot : Nat → Nat) (owners : Nat → Option Nat) :=
  let src := p.owner.pos pos distance / page
  owners (slot src) == some src

def PagedMatchProgram.record (p : PagedMatchProgram) (page pos distance : Nat) :=
  (p.recordFrom.pos pos distance / page, p.recordTo.pos pos distance / page)

def destinationC :=
  String.intercalate "\n" [
    "static uint8_t *destination(Output *out)",
    "{",
    s!"    if (out->pos % PAGE == {destinationProgram.boundary})" ++ " {",
    "        unsigned page = out->pos / PAGE;",
    "        unsigned slot = page_slot(out, page);",
    "        /* Replace before checking even the first source of the new page. */",
    "        out->owner[slot] = (uint16_t)page;",
    "        out->current = out->base + slot * PAGE;",
    "    }",
    "    return out->current + out->pos % PAGE;",
    "}"]

def advanceC :=
  let p := advanceProgram
  String.intercalate "\n" [
    "static void advance(Output *out, unsigned n)",
    "{",
    s!"    unsigned start = out->pos & ~(PAGE - {p.maskBias}u);",
    "    out->pos += n;",
    s!"    if (out->visit && (out->pos % PAGE == {p.boundary} || out->pos == out->size))" ++ " {",
    "        out->visit(out->arg, start, out->current, out->pos - start);",
    "    }",
    "}"]

def emitLiteralsC :=
  String.intercalate "\n" [
    "static bool emit_literals(const Frame *f, Output *out, Literals *lit, unsigned length)",
    "{",
    "    if (!length) return true;",
    "    if (!out->tape) {",
    "        uint8_t *dst = out->base + out->pos;",
    "        out->pos += length;",
    "        return copy_literals(f, lit, dst, length);",
    "    }",
    "    while (length) {",
    s!"        unsigned n = smaller(length, {literalEnd.room});",
    "        if (!copy_literals(f, lit, destination(out), n)) return false;",
    "        advance(out, n);",
    "        length -= n;",
    "    }",
    "    return true;",
    "}"]

def emitPagedMatchC :=
  let p := pagedMatch
  String.intercalate "\n" [
    "static bool emit_paged_match(Output *out, unsigned distance, unsigned length)",
    "{",
    "    if (!distance || distance > out->pos || distance > P2_WINDOW) return false;",
    "    while (length) {",
    "        uint8_t *dst = destination(out);",
    "        unsigned source = out->pos - distance;",
    s!"        unsigned slot = page_slot(out, {p.owner.text} / PAGE);",
    s!"        if (out->owner[slot] != {p.owner.text} / PAGE) return false;",
    "        /* Each fragment stays on one source and one destination page.",
    "         * Destinations only increase, so the last assignment wins. */",
    s!"        if (out->last_use) out->last_use[{p.recordFrom.text} / PAGE] = (uint16_t)({p.recordTo.text} / PAGE);",
    s!"        unsigned n = smaller(length, {p.first.room});",
    s!"        n = smaller(n, {p.second.room});",
    "        copy_match(dst, out->base + slot * PAGE + source % PAGE, distance, n);",
    "        advance(out, n);",
    "        length -= n;",
    "    }",
    "    return true;",
    "}"]

end RegScript.RestrictedC
