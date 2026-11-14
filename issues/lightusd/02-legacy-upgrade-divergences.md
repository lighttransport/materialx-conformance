# Legacy MaterialX upgrade divergences from the reference

Status: fixed in LightUSD `src/core/mtlx-dom.cc` (2026-11-14); kept for history.

`tests/run-upgrade-diff.py --corpus` re-labels each current MaterialX document as 1.22, 1.25, 1.36,
1.37 and 1.38, upgrades it with LightUSD (`lmtlxinfo --upgrade`) and with the reference wheel, and
compares the resolved dumps. Of 1,220 comparisons, 18 differed before the fixes and none do after.

| Class | Reference rule (MaterialXCore/Version.cpp) | LightUSD before |
| --- | --- | --- |
| Interface-name clash | 1.37 to 1.38: a node named like an interface name bound by a node in the same nodegraph is renamed with `createValidChildName` (`mix` to `mix2`) and its consumers redirected | name kept |
| Filename tokens | 1.35 to 1.36: every `filename`-typed element is rewritten with `%UDIM`/`%UVTILE` replaced; a value-less element gains an empty value | no value |
| Attribute renames | 1.22 to 1.23 `vector` to `vector3`; 1.34 to 1.35 `matrix` to `matrix44` and `default` to `value` | unchanged |

Only documents at or below 1.34 reach the third class, which is why the five TestSuite fixtures did
not expose it. Rules with no corpus exercise remain unverified in both directions.
