import RegScript.CSourceCurves

namespace RegScript.CSource.CurveLoad
open VM

/-- Observe the domain tag and descriptor bytes installed in the C machine. -/
def installed (arg : Curves.CurveArg) : Domain :=
  if arg.id = 0 then .named 0 else if arg.id = 1 then .named 1
  else .explicit arg.width arg.descriptor.tail

end RegScript.CSource.CurveLoad
