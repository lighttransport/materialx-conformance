# AGENTS.md

This repository contains the Lean model of MaterialX 1.39 and differential conformance tests
against LightUSD, LightRT and the reference MaterialX library. See `README.md` for setup.

## Conventions

- Every normative definition in `verif/lean/MtlxSpec` is a computable `def`; proofs are separate
  theorems. The first docstring line cites the vendored specification:
  `SPEC: MaterialX.Specification.md L126-130`. A declaration that formalizes a literal sentence
  adds `CLAIM: "<quote>" (L130)`; the quote is machine-checked against the cited lines.
- A divergence between the text and the reference implementation is tagged
  `SPEC-ISSUE: LEAN-NNN — <one line>` and gets a row in `verif/lean/ISSUES.md`. When the text and
  the reference disagree, model both readings (`resolveStrict` / `resolveRef`,
  `validNameChars` / `refValidNameChars`) and prove a witness theorem that separates them.
- Model strings are `Str = List Char`, not `String`: kernel `decide` cannot evaluate `String`
  operations in this toolchain. Numeric payloads are exact rationals; `Float` appears only in
  generators.
- No `sorry`, no project axioms, no `native_decide` (`Audit/Axioms.lean` enforces this).
- Files under `materialx/1.39/` are verbatim upstream copies. Never edit them.
- Generated certificate proofs (`MtlxSpec/AlbedoCertificates/`, `MtlxSpec/AlbedoCertificateData/`,
  `MtlxSpec/Extension/CapSliverCertData{,.lean}`) are gitignored and never committed; only their seeds (`verif/lean/certificates/albedo/`,
  `verif/lean/certificates/cap-sliver/`) are tracked. Rebuild them with
  `scripts/regenerate-albedo-certificates.py`. Never commit generated proof files over 256 KB.
  The legacy albedo cells are opt-in and not imported by `MtlxSpec`: the albedo table is
  certified through Rocq (`scripts/certify-albedo-table.py`, `usefulCertificates_of_rocq`).
- `MtlxSpec` is the core umbrella and `MtlxSpecExtension` the extension track
  (`MtlxSpec/Extension/`); each has its own axiom audit (`Audit/Axioms.lean`,
  `Audit/ExtensionAxioms.lean`). A new core module is imported by `MtlxSpec.lean`, and a new
  extension module by `MtlxSpecExtension.lean`.
- Lean builds and certificate generators run within `scripts/lean-resources.sh` limits: by
  default half the physical cores (`LEAN_CPUS`), 16 GB (`LEAN_MEM_GB`) and `LEAN_NUM_THREADS`
  set to `LEAN_CPUS`, which bounds lake's concurrent `lean` processes. Never start an unbounded
  `lake build`; see README "Resource limits". The full check is `scripts/verify-all.sh`
  (under one hour on 4 cores).
- After changing a generator run `lake exe mtlxspec-gen --out ../../tests/generated/lean` and
  refresh LightUSD's copy in `tests/core/generated/lean-mtlx/`.

## Web site (Cloudflare)

Sources: `web/site/` (report builder `build.mjs`, landing page `index.md`, `style.css`) and
`web/viewer/` (WASM kernel error explorer). `npm run build` writes the site to `dist/`
(gitignored); `npm run preview` serves it locally with wrangler. Cloudflare's deploy command
`npx wrangler deploy` runs the build itself (`build.command` in `wrangler.jsonc`) and uploads
`dist/`. `kernel.{js,wasm}` are committed because the Cloudflare build has no Emscripten:
rerun `web/viewer/build-wasm.sh` and commit them after changing `kernel_eval.c`.

## Git

Commit locally; ask the user before every push.

## Git Push Policy (mandatory pre-push checklist)

Before **any** `git push` (regular, force, or `--force-with-lease`) complete every step below.
Once a large binary, a credential or a personal path lands on `origin`, it stays in history.

### 1. Audit the commits about to leave the machine

Inspect the exact range (`git log --oneline @{upstream}..HEAD`, or `<remote-tip>..HEAD` for a
force push) and run the checks against **every** commit in it. Any offending commit blocks the
push; fix with `git rebase` (drop/edit) or `git filter-repo`, then re-run all checks.

```bash
RANGE="$(git rev-parse --abbrev-ref --symbolic-full-name @{upstream})..HEAD"
```

#### Check 1 — Credentials, personal paths, private asset names

Never push API keys, tokens, private keys, `.env`/`.netrc`/`.npmrc` auth, passwords, webhook
URLs, internal hostnames, or personal paths (`/home/<user>`, `/Users/<user>`, `C:\Users\<user>`,
machine-local mounts such as `/mnt/nvme*`).

```bash
# (a) credential-shaped strings
git diff "$RANGE" -- ':!**/*.md' ':!**/*.txt' \
  | grep -nIP 'AKIA[0-9A-Z]{16}|ASIA[0-9A-Z]{16}|AIza[0-9A-Za-z_\-]{35}|(?i)(api[_-]?key|secret|token|password|passwd|bearer|private[_-]?key)\s*[:=]' \
  || echo "No credential-shaped strings found in $RANGE"

# (b) personal paths in commit messages AND added lines (must be empty)
{ git log "$RANGE" --format='%B'; git diff "$RANGE" | grep '^+'; } \
  | grep -inE '/home/[a-z]|/Users/[A-Za-z]|C:\\Users\\|/mnt/nvme' \
  && echo "ABORT: personal path in messages or diff" \
  || echo "clean: no personal paths"

# (c) asset-like filenames in messages + added lines: eyeball, strip private ones
{ git log "$RANGE" --format='%B'; git diff "$RANGE" | grep '^+'; } \
  | grep -oiE '[A-Za-z0-9_-]{3,}\.(usdz|usda|usdc|mtlx|png|jpg|jpeg|exr|hdr|gltf|glb|fbx|obj)' \
  | sort -u
```

When available, also run the secret scanners (preferred over the grep heuristic; any finding
blocks the push and the secret is treated as compromised — rotate first):

```bash
BASE="$(git rev-parse "${RANGE%%..*}")"
REPO="$(git rev-parse --show-toplevel)"
BRANCH="$(git branch --show-current)"
MAIN_WT="$(git worktree list --porcelain | awk '/^worktree /{print $2; exit}')"

if command -v gitleaks >/dev/null 2>&1; then
  gitleaks detect --source "$REPO" --redact --log-opts="$RANGE" \
    && echo "gitleaks: clean over $RANGE" \
    || { echo "ABORT: gitleaks flagged secrets in $RANGE"; exit 1; }
else
  echo "gitleaks not installed; skipping."
fi

TRUFFLEHOG="${TRUFFLEHOG:-$HOME/go/bin/trufflehog}"
[ -x "$TRUFFLEHOG" ] || TRUFFLEHOG="$(command -v trufflehog || true)"
if [ -n "$TRUFFLEHOG" ] && [ -x "$TRUFFLEHOG" ]; then
  "$TRUFFLEHOG" git "file://$MAIN_WT" --since-commit="$BASE" --branch="$BRANCH" --fail \
    && echo "trufflehog: clean over $RANGE" \
    || { echo "ABORT: trufflehog flagged secrets in $RANGE"; exit 1; }
else
  echo "trufflehog not installed; skipping."
fi
```

#### Check 2 — No build artifacts

`build/`, `.lake/` (incl. `verif/lean/.lake/`), `*.olean`/`*.ilean`, `__pycache__/`, `*.pyc`,
`node_modules/`, object files/libraries, `tools/gpu/` compiled binaries, and the generated Pages
output (`dist/`, `.wrangler/`).

```bash
git diff --name-only "$RANGE" \
  | grep -E '(^|/)(build|\.lake|__pycache__|node_modules|CMakeFiles)/|\.(o|a|so|dylib|dll|obj|lib|pdb|pyc|olean|ilean|ninja_deps|ninja_log)$|^(dist|\.wrangler)/|^tools/gpu/(certify_albedo_gpu|hip_reflection_sweep|cpu_sweep)$' \
  && { echo "ABORT: build artifacts staged for push"; exit 1; } \
  || echo "No obvious build artifacts in $RANGE"
```

#### Check 3 — No unintended binary, data or scratch files

- Files over ~256 KB need a reason. Intentional, documented data: `scripts/lobe-error/*.json`,
  `doc/validation/*.json`, `verif/lean/certificates/**`,
  `web/viewer/kernel.{js,wasm}`. Anything else large: ask the user.
- Never commit AI-agent scratch: `.claude/`, `.codex/`, root-level goal prompts
  (`goal*.md`, `@goal*.md`), session notes, plan files.
- No PDFs, `.blend`, `.fbx`, `.glb`, `.exr`, `.hdr`, `.tif` or ad-hoc captures.

```bash
git diff --stat "$RANGE" | awk '$3 ~ /^[0-9]+$/ && $3+0 > 256 { print }' | head
git diff --name-only --diff-filter=A "$RANGE" \
  | grep -iE '\.(blend|fbx|glb|gltf|abc|exr|hdr|tif|tiff|pdf)$|(^|/)\.(claude|codex)/|^@?goal[^/]*\.md$|/captures?/' \
  && { echo "ABORT: unexpected binary/scratch paths in $RANGE"; exit 1; } \
  || echo "No flagged binary/scratch paths in $RANGE"
```

#### Check 4 — User permission (always, no exceptions)

After checks 1–3 pass, **stop and ask the user** — even if they said "push when done" earlier.
Authorization is single-shot. Summarize:

- branch and remote, fast-forward or force (for force: the orphaned commit hashes),
- commit count with a one-line summary per commit,
- audit results of checks 1–3 (and which scanners were skipped),
- the last relevant verification (`lake build`, `ctest`, pytest).

For an agreed force push use `--force-with-lease`, never `--force`.

### 2. After the push

- After a force push, record the previous remote tip in the conversation for recovery.
- Do not delete branches the user did not ask to delete.

### 3. If a check fails

- Credential leak: stop, tell the user, treat it as compromised (rotate first, scrub second).
- Stray artifact/scratch file: drop it from the range (`git rm --cached`, amend/rebase, or
  `git filter-repo --invert-paths --path <p>`), add it to `.gitignore`, re-run the checklist.
- Unclear large data: ask the user whether it belongs in the repo.
