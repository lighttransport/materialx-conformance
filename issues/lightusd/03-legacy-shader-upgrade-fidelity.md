# Legacy shader/shaderref upgrade fidelity

Status: open. LightUSD's `shader`/`shaderref` conversion (`UpgradeMtlxLegacyShaderFormat`) was shaped
by the two TestSuite fixtures and differs from the reference on four authored fixtures in
`tests/fixtures/legacy-upgrade/` (allowlisted in `tests/upgrade-diff-allowlist.txt`).

| Fixture | Reference | LightUSD |
| --- | --- | --- |
| `legacy_123_assign` | `shader` becomes a nodedef; the node comes from the `shaderref` and carries no copy of the shader's inputs | copies the shader's inputs (`base`) onto the node |
| `legacy_124_graphname` | an unreferenced `shader` yields no node | materializes a node with a graph-bound input |
| `legacy_126_opgraph` | graph-bound shader inputs stay on the nodedef | puts `graph=`/`out=` inputs on the node |
| `legacy_135_geomname_override` | `override` with a `publicname` binds its value on the node (`base=0.3`); nodedef keeps `type=surfaceshader`; `materialinherit` becomes `inherit` | override value dropped; nodedef type `color3`; inherited material becomes a node |

The override case is a semantic difference (a bound value is lost), the others are structural.
A faithful port of the 1.26 to 1.34 and 1.35 to 1.36 blocks of the reference `upgradeVersion` is
needed to close them; the ratchet fails if one of these starts to match without being removed from
the allowlist.
