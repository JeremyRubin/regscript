/-! A disjoint fixed-width copy and the seed-and-double match schedule.
The first always uses corresponding offsets. Each dispatch threshold is
also the width of the two writes it selects. -/
namespace RegScript.RestrictedC

inductive EndOffset where
  | start | finish

def EndOffset.eval (n width : Nat) : EndOffset → Nat
  | .start => 0
  | .finish => n - width

structure EndsProgram where
  first : EndOffset
  second : EndOffset

def copyEnds : EndsProgram := ⟨.start, .finish⟩

/-- dst and dst + done are writable. The source can be the match
history or the initialized prefix of the current destination. -/
inductive CopyTarget where
  | dst | cursor

inductive CopySource where
  | src | dst

structure Transfer where
  target : CopyTarget
  source : CopySource

structure MatchProgram where
  maximum : Nat
  tiers : List Nat
  minimum : Nat
  seed : Transfer
  step : Transfer

def copyMatch : MatchProgram where
  maximum := 64
  tiers := [32, 16, 8, 4]
  minimum := 2
  seed := ⟨.dst, .src⟩
  step := ⟨.cursor, .dst⟩

def MatchProgram.width (p : MatchProgram) (n : Nat) : Nat :=
  p.tiers.foldr (fun w next => if w ≤ n then w else next) p.minimum

private def EndOffset.render : EndOffset → String
  | .start => "    memcpy(dst, src, width);"
  | .finish => "    memcpy(dst + (n - width), src + (n - width), width);"

private def EndsProgram.render (p : EndsProgram) : String :=
  String.intercalate "\n" [
    "Z16_INLINE void copy_ends(uint8_t *dst, const uint8_t *src, unsigned n, unsigned width)",
    "{", p.first.render, p.second.render, "}"]

private def Transfer.render (op : Transfer) (count : String) :=
  let dst := match op.target with
    | .dst => "dst"
    | .cursor => "dst + done"
  let src := match op.source with
    | .src => "src"
    | .dst => "dst"
  s!"memcpy({dst}, {src}, {count});"

private def MatchProgram.render (p : MatchProgram) : String :=
  let rec casesFor (prior : String) : List Nat → List String
    | [] => [s!"        {prior}copy_ends(dst, src, n, {p.minimum});"]
    | w :: ws =>
      s!"        {prior}if (n >= {w}) copy_ends(dst, src, n, {w});" :: casesFor "else " ws
  String.intercalate "\n" ([
    "Z16_INLINE void copy_match(uint8_t *dst, const uint8_t *src, unsigned distance, unsigned n)",
    "{",
    s!"    if (n <= distance && n <= {p.maximum} && n >= {p.minimum}) " ++ "{"] ++
    casesFor "" p.tiers ++ [
    "        return;",
    "    }",
    "    /* Seed overlapping copies with one period, then double the initialized",
    "     * prefix. Both memcpy ranges are disjoint even at distance one. */",
    "    unsigned done = smaller(distance, n);",
    "    " ++ p.seed.render "done",
    "    while (done < n) {",
    "        unsigned chunk = smaller(done, n - done);",
    "        " ++ p.step.render "chunk",
    "        done += chunk;",
    "    }",
    "}"])

def copyEndsC := copyEnds.render
def copyMatchC := copyMatch.render

end RegScript.RestrictedC
