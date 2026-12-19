#!/usr/bin/env bash
# Compare a fresh source-only build with the released artifacts.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check --quiet SHA256SUMS.txt
mkdir -p .lake
work=$(mktemp -d .lake/rebuild.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work/.lake"
ln -s ../../packages "$work/.lake/packages"
cp -R .gitignore Housing Housing.lean README.md assumptions.tsv audit.py build.sh \
    lake-manifest.json lakefile.toml lean-toolchain main.tex reproduce.sh verify.py "$work/"
(cd "$work" && ./build.sh)
for target in Audit.lean main.pdf axioms.txt verification.txt SHA256SUMS.txt; do
    cmp "$target" "$work/$target"
    printf 'Identical %s\n' "$target"
done
sha256sum main.pdf axioms.txt verification.txt SHA256SUMS.txt
