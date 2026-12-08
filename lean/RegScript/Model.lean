namespace RegScript

abbrev Bytes := List UInt8
abbrev Register := Fin 15

/-- Bitcoin Script false includes zero encodings and negative zero. -/
def scriptTruthy (value : Bytes) : Bool :=
  !(value.all (· == 0) ||
    match value.reverse with
    | 0x80 :: rest => rest.all (· == 0)
    | _ => false)

end RegScript
