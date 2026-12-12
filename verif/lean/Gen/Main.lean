import Gen.Vectors.Value
import Gen.Vectors.Doc
import Gen.Vectors.Ops
import Gen.Vectors.OpsFloat
import Gen.Vectors.BsdfFloat
import Gen.Cli

/-!
`mtlxspec-gen --out DIR [--check]`

Writes every generated vector file into DIR, or with `--check` compares the in-memory content
with the files on disk and exits 1 on any drift (missing or different file); see `Gen.runGen`.
The extension track has its own generator, `mtlxspec-ext-gen` (`Gen.ExtMain`).
-/
open Gen

/-- The vendored standard library the evaluation vectors are resolved against, relative to
`verif/lean` (the working directory of `lake exe`). -/
def stdlibPath : System.FilePath := "../../materialx/1.39/libraries/stdlib/stdlib_defs.mtlx"

def allFiles : IO (List (String × String)) := do
  let stdlib ← IO.FS.readFile stdlibPath
  pure (ValueVec.files ++ DocVec.files ++ OpsVec.files stdlib ++ OpsFloatVec.files ++
    BsdfFloatVec.files)

def main (args : List String) : IO UInt32 := do
  Gen.runGen "mtlxspec-gen" (← allFiles) args
