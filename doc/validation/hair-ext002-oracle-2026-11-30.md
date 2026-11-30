# EXT-002 oracle validation and provenance (2026-11-30)

The authored EXT-002 definition library was validated against the installed
MaterialX 1.39 oracle from the main worktree's `build/materialx-oracle/`
site-packages. No authored node file was modified.

```sh
# without the wheel on PYTHONPATH (expected graceful skip):
python3 tests/hair_ext_oracle.py
# -> hair EXT-002 MaterialX oracle: SKIP (MaterialX not on PYTHONPATH)  [exit 0]

PYTHONPATH=/mnt/nvme02/work/materialx-conformance/build/materialx-oracle/site-packages \
  python3 tests/hair_ext_oracle.py
# -> hair EXT-002 MaterialX oracle: 4/4 nodedefs valid                 [exit 0]

(cd materialx/hair/1.0 && sha256sum -c --quiet SHA256SUMS)
# -> provenance OK
```

Result: **all four authored EXT-002 nodedefs validate against the installed
MaterialX oracle**. The SHA-256 provenance file is current; no refresh was
needed (no authored file changed). EXT-002 remains a local draft — nothing was
submitted upstream.
