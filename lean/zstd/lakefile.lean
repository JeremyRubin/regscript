import Lake
open Lake DSL System

package compactZstd

target decoder pkg : FilePath := do
  let codec := pkg.dir / ".." / ".." / "p2mr-program-compression"
  let header ← inputFile (codec / "z16.h") true
  let includeLean := #["-I", (← getLeanIncludeDir).toString]
  let objects ← #[codec / "z16.c", pkg.dir / "host.c"].mapM fun src => do
    let deps := Job.collectArray #[← inputFile src true, header]
    buildO (pkg.buildDir / src.fileName.get! |>.withExtension "o")
      (deps.map (·[0]!)) includeLean #["-std=c11", "-O2"]
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "zstdHost") objects
