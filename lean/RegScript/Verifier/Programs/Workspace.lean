import RegScript.Verifier.IR

namespace RegScript.RestrictedC.Verifier.Workspace

private def callFree : Expr :=
  (.convert .function "void (*)(void *)" (.fn "free" "void (void *)"))
private def callMalloc : Expr :=
  (.convert .function "void *(*)(unsigned long)" (.fn "malloc" "void *(unsigned long)"))
private def callRsWorkspaceAlloc : Expr :=
  (.convert .function "RsWorkspace *(*)(size_t, unsigned int, const RsExternalCells *, size_t)"
    (.fn "rs_workspace_alloc" "RsWorkspace *(size_t, unsigned int, const RsExternalCells *, size_t)"))
private def callUnits : Expr :=
  (.convert .function "size_t (*)(size_t, size_t)" (.fn "units" "size_t (size_t, size_t)"))

def rsWorkspaceAlloc : Program :=
  let prealloc : Expr := (.param "prealloc" sz)
  let slots : Expr := (.var "slots" u)
  let width : Expr := (.param "width" u)
  let stateSize : Expr := (.param "state_size" sz)
  let bytes : Expr := (.var "bytes" sz)
  let vAlignment : Expr := (.var "alignment" sz)
  let w : Expr := (.var "w" "RsWorkspace *")
  let external : Expr := (.param "external" "const RsExternalCells *")
  ⟨"rs_workspace_alloc", "RsWorkspace *", "", [
      (.named "prealloc" sz),
      (.named "width" u),
      (.named "external" "const RsExternalCells *"),
      (.named "state_size" sz)],
    (.block
      [
        (.branch
          (.op ">" i (.load prealloc) (.convert .integral sz (.enumVal "RS_STACK_LIMIT")))
          (.ret (.convert .nullPtr "RsWorkspace *" .null))
          .absent),
        (.declare
          [
            (.initialized "slots" u
              (.op "+" u
                (.convert .integral u (.enumVal "RS_REGISTERS"))
                (.cast .integral u (.load prealloc))))]),
        (.declare
          [
            (.initialized "bytes" sz
              (.op "+" "unsigned long"
                (.sizeOfTy "RsWorkspace")
                (.op "*" sz (.cast .integral sz (.load slots)) (.convert .integral sz (.load width)))))]),
        (.branch
          (.load stateSize)
          (.block
            [
              (.comment "The extension follows the byte cells in the same allocation."),
              (.declare [(.initialized "alignment" sz .alignment)]),
              (.eval
                (.op "=" sz bytes
                  (.op "*" sz
                    (.call sz callUnits [(.load bytes), (.load vAlignment)])
                    (.load vAlignment))))])
          .absent),
        (.declare
          [
            (.initialized "w" "RsWorkspace *"
              (.convert .bit "RsWorkspace *"
                (.call "void *" callMalloc [(.op "+" sz (.load bytes) (.load stateSize))])))]),
        (.branch (.unary "!" i (.load w)) (.ret (.convert .nullPtr "RsWorkspace *" .null)) .absent),
        (.eval
          (.op "=" "const RsExternalCells *"
            (.arrow "external" "const RsExternalCells *" (.load w))
            (.load external))),
        (.eval
          (.op "=" "void *"
            (.arrow "external_state" "void *" (.load w))
            (.convert .bit "void *"
              (.cond "uint8_t *"
                (.load stateSize)
                (.op "+" "uint8_t *" (.cast .bit "uint8_t *" (.load w)) (.load bytes))
                (.convert .nullPtr "uint8_t *" .null))))),
        (.eval
          (.op "=" "RsWorkspaceError"
            (.arrow "error" "RsWorkspaceError" (.load w))
            (.convert .integral "RsWorkspaceError" (.enumVal "RS_WORKSPACE_OK")))),
        (.eval (.op "=" u (.arrow "resident_slots" u (.load w)) (.load slots))),
        (.eval (.op "=" u (.arrow "cell_width" u (.load w)) (.load width))),
        (.ret (.load w))])⟩

def rsWorkspaceCreateMemory : Program :=
  let prealloc : Expr := (.param "prealloc" sz)
  ⟨"rs_workspace_create_memory", "RsWorkspace *", "", [(.named "prealloc" sz)],
    (.block
      [
        (.ret
          (.call "RsWorkspace *" callRsWorkspaceAlloc
            [
              (.load prealloc),
              (.convert .integral u (.enumVal "RS_VALUE_BYTES")),
              (.convert .nullPtr "const RsExternalCells *" .null),
              (.convert .integral sz (.num 0 i))]))])⟩

def rsWorkspaceFinish : Program :=
  let w : Expr := (.param "w" "RsWorkspace *")
  ⟨"rs_workspace_finish", b, "", [(.named "w" "RsWorkspace *")],
    (.block
      [
        (.branch
          (.load (.arrow "external" "const RsExternalCells *" (.load w)))
          (.eval
            (.call "void"
              (.convert .unqual "void (*)(RsWorkspace *)"
                (.arrow "finish" "void (*const)(RsWorkspace *)"
                  (.load (.arrow "external" "const RsExternalCells *" (.load w)))))
              [(.load w)]))
          .absent),
        (.ret
          (.convert .truth b
            (.op "==" i
              (.convert .integral u (.load (.arrow "error" "RsWorkspaceError" (.load w))))
              (.convert .integral u (.enumVal "RS_WORKSPACE_OK")))))])⟩

def rsWorkspaceDestroy : Program :=
  let w : Expr := (.param "w" "RsWorkspace *")
  ⟨"rs_workspace_destroy", "void", "", [(.named "w" "RsWorkspace *")],
    (.block [(.eval (.call "void" callFree [(.convert .bit "void *" (.load w))]))])⟩

def rsWorkspaceError : Program :=
  let w : Expr := (.param "w" "const RsWorkspace *")
  ⟨"rs_workspace_error", "RsWorkspaceError", "", [(.named "w" "const RsWorkspace *")],
    (.block
      [
        (.ret
          (.convert .unqual "RsWorkspaceError" (.arrow "error" "const RsWorkspaceError" (.load w))))])⟩

def programs := [
  rsWorkspaceAlloc,
  rsWorkspaceCreateMemory,
  rsWorkspaceFinish,
  rsWorkspaceDestroy,
  rsWorkspaceError]

end RegScript.RestrictedC.Verifier.Workspace
