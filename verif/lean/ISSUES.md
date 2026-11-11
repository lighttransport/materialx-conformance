# Findings registry

Every row is tagged `SPEC-ISSUE: LEAN-NNN` at the Lean declaration that models it
(`scripts/check-lean-issues.sh` enforces the bijection) and cites the vendored
specification by document and line (`scripts/check-lean-spec-citations.py` checks
that the quoted text is at the cited lines).

`spec` names a document under `materialx/1.39/spec/` (`Specification` =
`MaterialX.Specification.md`, `StandardNodes`, `PBRSpec`, `GeomExts`, `Supplement`).

Status values:

- `confirmed` — the divergence between the specification text and the reference
  MaterialX library (wheel 1.39.5) was reproduced by running the reference.
- `candidate` — derived from the text and the reference source; not yet reproduced.
- `note` — an underspecification with no observable divergence.

Kinds: `spec-gap` (the text does not determine the behaviour), `ref-differs` (the
reference contradicts the text), `impl-bug` (LightUSD or LightRT contradicted both
and was fixed).

ID ranges: 0xx document format and values, 1xx nodedefs and graphs, 2xx
math/channel/conditional nodes, 3xx compositing/adjustment/color, 4xx procedural and
noise, 5xx texture, 6xx pbrlib BSDFs, 7xx OpenPBR, 8xx geometric and units.

| id | decl | spec | claim / defect | kind | status |
| --- | --- | --- | --- | --- | --- |
| LEAN-001 | `parseInt`, `parseDec` | Specification L159-164 | Numeric literal syntax is given only by two examples ("1", "1.0"); sign, exponent, leading/trailing dot and trailing characters are undefined. The reference uses stream extraction: `1.0abc` reads as 1.0, `0x10` as 0, and the integer `1.7` as 1. The model accepts `[+-]? digits? ('.' digits?)? ([eE][+-]? digits)?` over the whole token. | spec-gap | confirmed |
| LEAN-002 | `fields`, `refTokens` | Specification L177 | "separated by commas (with or without whitespace)": the reference also splits on spaces and drops empty tokens, so `1 2 3`, `1,,2,3` and `1,2,3,` are all accepted as a color3. | ref-differs | confirmed |
| LEAN-003 | `validNameChars`, `refValidNameChars` | Specification L130 | "MaterialX names are case-sensitive and are not allowed to begin with a digit": the reference `isValidName` accepts `1abc`, the empty string and names containing `:`. | ref-differs | confirmed |
| LEAN-004 | `defaultValue` | Specification L623 | "an appropriate-length array consisting of the default value for the array's base type": the length is not defined; the model uses the empty array. | spec-gap | note |
| LEAN-005 | `splitStrArrayAux`, `refParseStrArray` | Specification L324 | "a comma or semicolon preceded by a backslash is interpreted as a regular comma or semicolon rather than as a separator": the reference does not implement the escapes; `a\,b, c` yields three members `a\`, `b`, `c`. | ref-differs | confirmed |
| LEAN-006 | `addUnique` | Specification L128 | "no two elements within the same scope (i.e. elements with the same parent) may share a name": the reference reader silently keeps the first of two same-named siblings instead of rejecting the document. | ref-differs | confirmed |
| LEAN-007 | `expand`, `expandInPlace` | Specification L326 | "the children of which are added to the root element of the including document": neither position nor precedence is specified. The reference imports every include before the document's own children, so an included element shadows a same-named local one that precedes the `xi:include`. | spec-gap | confirmed |
| LEAN-008 | `tokenSubsts` | Specification L578 | "The value of a specified token declared in the containing nodegraph's <nodedef> interface": the reference also substitutes tokens declared on the node itself, on a compound nodegraph and on any enclosing element (TestSuite `token_graph.mtlx` relies on it). | ref-differs | confirmed |
| LEAN-101 | `resolveStrict`, `resolveRef` | Specification L605 | "the types of a node's inputs and outputs are sufficient to disambiguate which signature of the applicable version of a node is intended": an instance that omits inputs agrees with several signatures (e.g. `multiply` color3 × color3 and color3 × float). No rule is given; the reference takes the first definition in document order. Nine nodes of `stdlib_ng.mtlx` are resolved this way. | spec-gap | confirmed |
| LEAN-103 | `versionCompatible`, `refVersionCompatible` | Specification L960 | "the minor version is assumed to be \"0\" if not provided": the reference compares version strings byte for byte, so a node requesting version `2` does not find the nodedef declared `2.0`. | ref-differs | confirmed |
| LEAN-104 | `outTypeOf` | Specification L970 | "NodeDefs must define one or more child <output> elements": the reference accepts a nodedef without outputs and reports its type as `color3` (TestSuite `_options.mtlx`). | ref-differs | confirmed |
