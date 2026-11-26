# Proposed 4-hour goal prompt

**Objective**

> Restore and rerun the full configured MaterialX conformance suite with MaterialXView and OSL oracles, close one tractable item from the remaining OpenPBR formalization list, and commit the evidence locally. No push, no unverified claims.

**Prerequisite facts found (use these, don’t rediscover)**

- OSL prefix complete: `/mnt/nvme01/tmp/mtlx-osl-verif/install` has `bin/{oslc,testrender,mtlx_osl_render}` and `share/OSL/shaders/stdosl.h`.
- **Blocked**: no `MaterialXView` executable found under `/mnt/nvme0{1,2}`; `MTLXSPEC_REQUIRE_FULL_SUITE=ON` requires `LIGHTUSD_ROOT/src/core/mtlx-resolve.cc`, which is absent after LightUSD’s C11 rewrite (`doc/STATUS.md:229`); oracle site-packages absent in the current build tree (`scripts/setup-oracle.sh` exists).
- Gate tree `/tmp/opencode/mtlx-build-gate` currently has all oracle cache variables empty and `MTLXSPEC_REQUIRE_FULL_SUITE:BOOL=OFF`.

**Timeboxes**

1. **0:20 — feasibility gate.** Run `scripts/setup-oracle.sh`, locate/build MaterialXView, and check the missing `mtlx-resolve.cc`. If an external prerequisite cannot be restored, stop that branch and record the exact missing path as a concrete blocker; do not claim a full-suite pass.
2. **1:30 — full suite.** Configure a fresh tree with `MTLXSPEC_REQUIRE_FULL_SUITE=ON`, `MATERIALX_ROOT`, `LIGHTRT_ROOT`, `LIGHTUSD_ROOT`, `LIGHTUSD_BUILD_DIR`, `OSL_INSTALL`, `MATERIALX_VIEW`, `ORACLE_PYTHON{PATH}`; run full `ctest`, capture counts, pass/skip/fail and any MaterialXView/OSL gate output. If still blocked, run the maximal feasible subset (OSL comparison gates directly, as in `validation/osl-2026-11-18.md`) and label it explicitly as a subset.
3. **1:30 — one formalization item.** Triage `doc/STATUS.md:466`; implement one pure-Lean, self-contained item (candidate: *finite midpoint/pipeline completion*, since `VndfMidpoint.lean`/`Check/VndfMidpoint.lean` already provide the certified-midpoint base). Must compile, enter the umbrella, and pass the axiom audit with no `sorry`/`native_decide`.
4. **0:40 — docs + commit.** Record the exact commands, counts, blocker or pass, new theorems, and audit numbers in `doc/STATUS.md` and the relevant `doc/validation/*.md`; one local commit; verify `git status -sb` and confirm no push.

**Completion criteria**

- A recorded full-suite `ctest` invocation with test counts and oracle provenance — **or** a concrete, evidence-backed blocker plus the maximal subset results, explicitly not called a full pass.
- At least one new theorem from Open work item 2, axiom-clean and audited.
- Docs updated; one local commit; nothing pushed.

**Settings**: `max_duration_seconds: 14400`, `max_auto_turns: 60`.

**Constraints**: cite command output for every claim; no stopping to ask; no real-GPU exhaustive run without consent; do not modify other agents’ uncommitted work; do not relabel a subset as a full suite.
