import Gen.Vectors.LightBsdf
import Gen.Vectors.NestedMedia
import Gen.Vectors.MediaAbsorb
import Gen.Cli

/-!
`mtlxspec-ext-gen --out DIR [--check]`

Vector generator of the extension track (`MtlxSpec/Extension/`). It is a separate executable so
that `mtlxspec-gen` keeps depending on the core umbrella only.
-/
def main (args : List String) : IO UInt32 :=
  Gen.runGen "mtlxspec-ext-gen" (Gen.LightBsdfVec.files ++ Gen.NestedMediaVec.files ++
    Gen.MediaAbsorbVec.files) args
