#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$HOME/.local/bin:$PATH"
export LEAN_NUM_THREADS=4 SOURCE_DATE_EPOCH=1704067200 TZ=UTC
unset PYTHONOPTIMIZE
mkdir -p .lake
if [[ ! -e .lake/packages && ! -L .lake/packages ]]; then
    ln -s ${MATHLIB_PACKAGES:-../../mathlib-cache} .lake/packages
fi
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean
lean --version | grep -F 'version 4.33.1,'
lake build
python3 audit.py generate
lake env lean Audit.lean > axioms.txt
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex >.lake/typeset.log 2>&1 || {
    tail -40 .lake/typeset.log >&2
    exit 1
}
mv main.log .lake/main.log
if grep -E 'Overfull|Underfull|Warning|Missing character|undefined references' .lake/main.log; then
    exit 1
fi
python3 audit.py
sha256sum --check SHA256SUMS.txt
