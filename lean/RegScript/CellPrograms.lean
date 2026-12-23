/-! Named and overflow cell access. Reads and writes share the address
and inline-size decisions. The provider calls are explicit effects in
the memory model. -/
namespace RegScript.RestrictedC

inductive CellBound where
  | registers
  | residentSlots

def CellBound.eval (registers residentSlots : Nat) : CellBound → Nat
  | .registers => registers
  | .residentSlots => residentSlots

private def CellBound.render : CellBound → String
  | .registers => "RS_REGISTERS"
  | .residentSlots => "w->resident_slots"

def residentProgram : CellBound × CellBound := (.registers, .residentSlots)

def cellIsResidentC := String.intercalate "\n" [
  "static bool cell_is_resident(const RsWorkspace *w, unsigned slot)", "{",
  s!"    return slot < {residentProgram.1.render} || slot < {residentProgram.2.render};", "}"]

inductive CellLimit where
  | exceeds
  | reaches

def CellLimit.eval (n width : Nat) : CellLimit → Prop
  | .exceeds => n > width
  | .reaches => n ≥ width

instance (n width : Nat) (c : CellLimit) : Decidable (c.eval n width) :=
  match c with
  | .exceeds => inferInstanceAs (Decidable (n > width))
  | .reaches => inferInstanceAs (Decidable (n ≥ width))

private def CellLimit.render : CellLimit → String
  | .exceeds => ">"
  | .reaches => ">="

def externalCell := CellLimit.exceeds

def readCellC := String.intercalate "\n" [
  "static bool read_cell(Machine *m, unsigned slot, RsSpan *out)", "{",
  "    if (m->deques && (m->deques->dirty & (1u << slot))) {",
  "        RegisterShadow *shadow = m->deques->shadow;",
  "        *out = (RsSpan){shadow->data[slot], shadow->length[slot]};",
  "        return true;",
  "    }",
  "    RsWorkspace *w = m->w;",
  "    const uint8_t *data = cell_is_resident(w, slot)",
  "        ? w->payload + slot * w->cell_width",
  "        : w->overflow[slot - w->resident_slots];",
  "    size_t len = w->length[slot];",
  s!"    if (len {externalCell.render} w->cell_width) return w->external->fetch(m, data, len, out);",
  "    *out = (RsSpan){data, len};", "    return true;", "}"]

inductive CellStep where
  | address
  | transfer (limit : CellLimit)
  | setLength
  | ret (success : Bool)

def writeCellProgram : List CellStep := [.address, .transfer externalCell, .setLength, .ret true]

private def CellStep.render : CellStep → List String
  | .address => ["    if (cell_is_resident(w, slot)) {",
      "        data = w->payload + slot * w->cell_width;", "    } else {",
      "        data = rs_overflow_data(w, slot - w->resident_slots);",
      "        if (!data) return false;", "    }"]
  | .transfer limit => ["    if (value.len " ++ limit.render ++ " w->cell_width) {",
      "        if (!w->external->store(m, data, value)) return false;",
      "    } else if (value.len) {", "        memmove(data, value.data, value.len);", "    }"]
  | .setLength => ["    w->length[slot] = (uint16_t)value.len;"]
  | .ret success => [s!"    return {success};"]

def writeCellC := String.intercalate "\n" (
  ["static bool write_cell(Machine *m, unsigned slot, RsSpan value)", "{",
  "    if (m->deques && (m->deques->preserve & (1u << slot))) {",
  "        RegisterShadow *shadow = m->deques->shadow;",
  "        if (value.len) memmove(shadow->data[slot], value.data, value.len);",
  "        shadow->length[slot] = (uint16_t)value.len;",
  "        m->deques->dirty |= 1u << slot;",
  "        return true;",
  "    }",
   "    RsWorkspace *w = m->w;", "    uint8_t *data;"] ++
  writeCellProgram.flatMap CellStep.render ++ ["}"])

end RegScript.RestrictedC
