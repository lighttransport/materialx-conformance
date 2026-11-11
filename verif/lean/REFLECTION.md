# Reflection table: Lean ↔ implementation

One row per reflected definition. "Vectors" are the committed `tests/generated/lean/*.inc`
tables replayed by LightUSD's `tests/core/test_mtlx_lean_vectors.cc` (ctest
`core_test_mtlx_lean_vectors`). "Dump" is the three-way byte comparison of the canonical
resolved-document dump (`tests/run-dump-diff.py`).

| Lean | LightUSD (`src/core/mtlx-resolve.cc`) | Test |
| --- | --- | --- |
| `validNameChars`, `refValidNameChars` | `IsValidMtlxName`, `IsReferenceValidMtlxName` | `MTLX_NAME` vectors (30 rows) |
| `parseValue`, `parseDec`, `parseInt`, `fields`, `parseStrArray` | `ParseMtlxValue` (`ParseFloatToken`, `ParseIntToken`, `Fields`, `SplitStringArray`) | `MTLX_VALUE` vectors (88 rows) |
| `defaultValue` | `DefaultMtlxValue` | `MTLX_DEFAULT` vectors (20 rows) |
| `parseXml`, `decodeEntities` | `ParseMtlxXml`, `DecodeEntities` | every vector with XML input; dump |
| `scopedAttr`, `activeColorSpace` | `ScopedMtlxAttr`, `ActiveMtlxColorSpace` | `MTLX_SCOPE` vectors; dump |
| `resolvedFilename`, `tokenSubsts`, `substTokens` | `ResolvedMtlxFilename` | `MTLX_SCOPE` vectors; dump |
| `expand`, `importLibrary`, `distribute`, `qualifyName`, `addUnique` | `ExpandMtlxIncludes`, `ImportLibrary`, `AddUnique` | `MTLX_INCLUDE` vectors (7 rows); dump on `tests/fixtures/include` |
| `NodeDef.ofElem`, `activeInputs`, `activeOutputs`, `outTypeOf` | `MtlxLibrary::AddNodeDef`, `ActiveInputs`, `ActiveOutputs`, `OutType` | `MTLX_DUMP` vectors; dump |
| `versionCompatible`, `parseNodeVersion` | `VersionCompatible`, `ParseNodeVersion` | `MTLX_RESOLVE` vectors |
| `resolveStrict`, `resolveRef`, `resolveRough`, `lookupKeys`, `findNamed` | `MtlxLibrary::ResolveStrict`, `ResolveReference`, `ResolveRough`, `Candidates`, `FindNamed` | `MTLX_RESOLVE` vectors (17 rows); dump |
| `dumpDoc` | `DumpMtlxDocument` | `MTLX_DUMP` vectors (3 documents); dump over 252 corpus files |
| `evalNode`, `Denotes.unique`, `denotes_total` | (graph evaluation: LightRT `mtlx_eval.c`, Phase 2) | proofs; `mtlxspec-test` |
