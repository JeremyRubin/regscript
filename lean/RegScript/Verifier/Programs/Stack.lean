import RegScript.Verifier.Programs.Batch

namespace RegScript.RestrictedC.Verifier.Stack

def cursor (rules : Batch.BatchRules) : Program :=
  let selector : Expr := (.param "selector" w32)
  let d : Expr := (.param "d" "Deques *")
  let bank : Expr := (.param "bank" "unsigned int *")
  let slot : Expr := (.var "slot" u)
  let age : Expr := (.param "age" "uint64_t *")
  let n : Expr := (.param "n" w32)
  let previous : Expr := (.var "previous" rules.cursorType)
  let position := Expr.index rules.cursorType (.load (.arrow "ages" "uint32_t *" (.load d))) (.load slot)
  let delta : Expr := (.var "delta" "int64_t")
  let nextAge : Expr := (.var "next" "int64_t")
  let live : Expr := (.var "live" w32)
  ⟨"rs_cursor", b, "", [
      (.named "d" "Deques *"),
      (.named "selector" w32),
      (.named "n" w32),
      (.named "bank" "unsigned int *"),
      (.named "age" "uint64_t *")],
    (.block
      [
        (.branch
          (.op "||" i
            (.unary "!" i (.load selector))
            (.op ">" i
              (.load selector)
              (.op "*" u
                (.convert .integral u (.num 2 i))
                (.load (.arrow "cursor_count" u (.load d))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "slot" u
              (.op "/" w32
                (.group (.op "-" w32 (.load selector) (.convert .integral w32 (.num rules.firstCursor i))))
                (.convert .integral w32 (.num 2 i))))]),
        (.eval
          (.op "=" u
            (.unary "*" u (.load bank))
            (.convert .integral u
              (.load
                (.index w8
                  (.convert .array "uint8_t *" (.arrow "cursor_banks" rules.bindingType (.load d)))
                  (.load slot)))))),
        (.branch (.unary "!" i (.load age)) (.ret (.convert .truth b .yes)) .absent),
        (.declare [(.initialized "next" "int64_t" (.convert .integral "int64_t" (.load n)))]),
        (.branch
          (.op "&" w32 (.load selector) (.convert .integral w32 (.num 1 i)))
          (.block
            [
              (.declare [(.initialized "previous" rules.cursorType (.load position))]),
              (.declare
                [
                  (.initialized "delta" "int64_t"
                    (.convert .integral "int64_t" (.op ">>" w32 (.load n) (.num rules.shift i))))]),
              (.branch
                (.op "&" w32 (.load n) (.convert .integral w32 (.num rules.signMask i)))
                (.eval
                  (.op "=" "int64_t" delta
                    (.op "-" "int64_t"
                      (.unary "-" "int64_t" (.load delta))
                      (.convert .integral "int64_t" (.num rules.negativeBias i)))))
                .absent),
              (.eval
                (.op "=" "int64_t" nextAge
                  (.op "+" "int64_t" (.convert .integral "int64_t" (.load previous)) (.load delta))))])
          .absent),
        (.branch
          (.op "||" i
            (.op "<" i (.load nextAge) (.convert .integral "int64_t" (.num 0 i)))
            (.op ">=" i
              (.load nextAge)
              (.convert .integral "int64_t"
                (.load
                  (.dot "count" w32
                    (.index "DequeBank"
                      (.convert .array "DequeBank *" (.arrow "banks" "DequeBank[64]" (.load d)))
                      (.load (.unary "*" u (.load bank)))))))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare [(.initialized "live" w32 (.cast .integral w32 (.load nextAge)))]),
        (.eval (.op "=" w32 position (.load live))),
        (.eval (.op "=" w64 (.unary "*" w64 (.load age)) (.convert .integral w64 (.load live)))),
        (.ret (.convert .truth b .yes))])⟩

def rsCursor := cursor Batch.batchRules

def programs := [
  rsCursor]

end RegScript.RestrictedC.Verifier.Stack
