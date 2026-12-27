#!/usr/bin/env bash
# Build a reviewable site locally. Deployment is a separate, opt-in CI job.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean -DwarningAsError=true Check.lean
(cd paper && latexmk -pdf -halt-on-error -interaction=nonstopmode paper.tex)
leanblueprint all
python3 blueprint/graphs.py
(cd docbuild && lake build Tom41:docs)
python3 website/assemble.py
