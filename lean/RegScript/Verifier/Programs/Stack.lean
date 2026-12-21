import RegScript.Verifier.IR

namespace RegScript.RestrictedC.Verifier.Stack

private def callDebit : Expr :=
  (.convert .function "_Bool (*)(Machine *, size_t)" (.fn "debit" "_Bool (Machine *, size_t)"))
private def callMemmove : Expr :=
  (.convert .function "void *(*)(void *, const void *, unsigned long)"
    (.fn "memmove" "void *(void *, const void *, unsigned long)"))
private def callPush : Expr :=
  (.convert .function "_Bool (*)(Machine *, _Bool, RsSpan)"
    (.fn "push" "_Bool (Machine *, _Bool, RsSpan)"))
private def callReadCell : Expr :=
  (.convert .function "_Bool (*)(Machine *, unsigned int, RsSpan *)"
    (.fn "read_cell" "_Bool (Machine *, unsigned int, RsSpan *)"))
private def callReleaseCell : Expr :=
  (.convert .function "void (*)(Machine *, uint16_t)"
    (.fn "release_cell" "void (Machine *, uint16_t)"))
private def callUnits : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))

def allocCell : Program :=
  let m : Expr := (.param "m" "Machine *")
  let id : Expr := (.var "id" w16)
  ⟨"alloc_cell", w16, "static ", [(.named "m" "Machine *")],
    (.block
      [
        (.branch
          (.op "==" i (.convert .integral i (.load (.arrow "free_head" w16 (.load m)))) (.maxVal 16))
          (.ret (.post "++" w16 (.arrow "used" w16 (.load m))))
          .absent),
        (.declare [(.initialized "id" w16 (.load (.arrow "free_head" w16 (.load m))))]),
        (.eval
          (.op "=" w16
            (.arrow "free_head" w16 (.load m))
            (.load
              (.index w16
                (.convert .array "uint16_t *"
                  (.arrow "length" "uint16_t[1015]" (.load (.arrow "w" "RsWorkspace *" (.load m)))))
                (.op "+" i (.enumVal "RS_REGISTERS") (.convert .integral i (.load id))))))),
        (.ret (.load id))])⟩

def releaseCell : Program :=
  let m : Expr := (.param "m" "Machine *")
  let id : Expr := (.param "id" w16)
  ⟨"release_cell", "void", "static ", [(.named "m" "Machine *"), (.named "id" w16)],
    (.block
      [
        (.eval
          (.op "=" w16
            (.index w16
              (.convert .array "uint16_t *"
                (.arrow "length" "uint16_t[1015]" (.load (.arrow "w" "RsWorkspace *" (.load m)))))
              (.op "+" i (.enumVal "RS_REGISTERS") (.convert .integral i (.load id))))
            (.load (.arrow "free_head" w16 (.load m))))),
        (.eval (.op "=" w16 (.arrow "free_head" w16 (.load m)) (.load id)))])⟩

def rsAltPush : Program :=
  let m : Expr := (.param "m" "Machine *")
  let value : Expr := (.param "value" "RsSpan")
  ⟨"rs_alt_push", b, "", [(.named "m" "Machine *"), (.named "value" "RsSpan")],
    (.block [(.ret (.call b callPush [(.load m), (.convert .truth b .yes), (.load value)]))])⟩

def rsAltPop : Program :=
  let m : Expr := (.param "m" "Machine *")
  let id : Expr := (.var "id" w16)
  let vOut : Expr := (.param "out" "RsSpan *")
  ⟨"rs_alt_pop", b, "", [(.named "m" "Machine *"), (.named "out" "RsSpan *")],
    (.block
      [
        (.branch
          (.load (.arrow "deques" "Deques *" (.load m)))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.unary "!" i (.load (.arrow "alt_count" w16 (.load m))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "id" w16
              (.load
                (.index w16
                  (.convert .array "uint16_t *"
                    (.arrow "order" "uint16_t[1000]" (.load (.arrow "w" "RsWorkspace *" (.load m)))))
                  (.op "-" i
                    (.enumVal "RS_STACK_LIMIT")
                    (.convert .integral i (.post "--" w16 (.arrow "alt_count" w16 (.load m))))))))]),
        (.branch
          (.unary "!" i
            (.call b callReadCell
              [
                (.load m),
                (.convert .integral u
                  (.op "+" i (.enumVal "RS_REGISTERS") (.convert .integral i (.load id)))),
                (.load vOut)]))
          (.ret (.convert .truth b .no))
          .absent),
        (.eval (.call "void" callReleaseCell [(.load m), (.load id)])),
        (.ret (.convert .truth b .yes))])⟩

def rsStackAt : Program :=
  let m : Expr := (.param "m" "Machine *")
  let index : Expr := (.param "index" sz)
  let order : Expr := (.var "order" "uint16_t *")
  let pos : Expr := (.var "pos" sz)
  let id : Expr := (.var "id" w16)
  let slot : Expr := (.var "slot" u)
  let remove : Expr := (.param "remove" b)
  let vOut : Expr := (.param "out" "RsSpan *")
  ⟨"rs_stack_at", b, "", [(.named "m" "Machine *"), (.named "index" sz), (.named "remove" b), (.named "out" "RsSpan *")],
    (.block
      [
        (.branch
          (.load (.arrow "deques" "Deques *" (.load m)))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.op ">=" i
            (.load index)
            (.convert .integral sz (.load (.arrow "main_count" w16 (.load m)))))
          (.ret (.convert .truth b .no))
          .absent),
        (.declare
          [
            (.initialized "pos" sz
              (.op "-" sz
                (.convert .integral sz
                  (.op "-" i
                    (.convert .integral i (.load (.arrow "main_count" w16 (.load m))))
                    (.num 1 i)))
                (.load index)))]),
        (.declare
          [
            (.initialized "order" "uint16_t *"
              (.convert .array "uint16_t *"
                (.arrow "order" "uint16_t[1000]" (.load (.arrow "w" "RsWorkspace *" (.load m))))))]),
        (.declare [(.initialized "id" w16 (.load (.index w16 (.load order) (.load pos))))]),
        (.declare
          [
            (.initialized "slot" u
              (.convert .integral u
                (.op "+" i (.enumVal "RS_REGISTERS") (.convert .integral i (.load id)))))]),
        (.comment "PEEK and TAKE pay for the value and any index shift before fetching."),
        (.branch
          (.op "||" i
            (.unary "!" i
              (.call b callDebit
                [
                  (.load m),
                  (.op "+" sz
                    (.call sz callUnits
                      [
                        (.convert .integral sz
                          (.load
                            (.index w16
                              (.convert .array "uint16_t *"
                                (.arrow "length" "uint16_t[1015]"
                                  (.load (.arrow "w" "RsWorkspace *" (.load m)))))
                              (.load slot)))),
                        (.convert .integral sz (.num 8 i))])
                    (.group
                      (.cond sz
                        (.convert .integral i (.load remove))
                        (.load index)
                        (.convert .integral sz (.num 0 i)))))]))
            (.unary "!" i (.call b callReadCell [(.load m), (.load slot), (.load vOut)])))
          (.ret (.convert .truth b .no))
          .absent),
        (.branch
          (.load remove)
          (.block
            [
              (.eval
                (.call "void *" callMemmove
                  [
                    (.convert .bit "void *" (.op "+" "uint16_t *" (.load order) (.load pos))),
                    (.convert .bit "const void *"
                      (.op "+" "uint16_t *"
                        (.op "+" "uint16_t *" (.load order) (.load pos))
                        (.num 1 i))),
                    (.op "*" "unsigned long"
                      (.load index)
                      (.sizeOfExpr (.group (.unary "*" w16 (.load order)))))])),
              (.eval (.unary "--" w16 (.arrow "main_count" w16 (.load m)))),
              (.eval (.call "void" callReleaseCell [(.load m), (.load id)]))])
          .absent),
        (.ret (.convert .truth b .yes))])⟩

def programs := [
  allocCell,
  releaseCell,
  rsAltPush,
  rsAltPop,
  rsStackAt]

end RegScript.RestrictedC.Verifier.Stack
