# Provenance

The files in this directory are verbatim, unmodified copies of files from the
MaterialX project, redistributed under the Apache License 2.0 (see `LICENSE`).
Do NOT edit them; to update, replace them with byte-identical copies from a
newer upstream commit in a new version directory and regenerate `SHA256SUMS`.

- Upstream repository: <https://github.com/AcademySoftwareFoundation/MaterialX>
- Upstream commit: `9176de82cd993bace533b734e17f9ca738061714` (2026-11-03, library version 1.39.6)
- Specification version string: "Version 1.39"

| Path here | Upstream path |
| --- | --- |
| `spec/MaterialX.Specification.md` | `documents/Specification/MaterialX.Specification.md` |
| `spec/MaterialX.StandardNodes.md` | `documents/Specification/MaterialX.StandardNodes.md` |
| `spec/MaterialX.PBRSpec.md` | `documents/Specification/MaterialX.PBRSpec.md` |
| `spec/MaterialX.GeomExts.md` | `documents/Specification/MaterialX.GeomExts.md` |
| `spec/MaterialX.Supplement.md` | `documents/Specification/MaterialX.Supplement.md` |
| `libraries/{stdlib,pbrlib,bxdf,cmlib}/*.mtlx` | `libraries/{stdlib,pbrlib,bxdf,cmlib}/*.mtlx` |
| `LICENSE` | `LICENSE` |

Line citations of the form `L<n>` in `verif/lean` refer to these copies.

Verify integrity:

```bash
cd materialx/1.39 && sha256sum -c SHA256SUMS
```
