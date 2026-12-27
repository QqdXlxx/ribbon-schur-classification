#!/usr/bin/env bash
# Assemble a private local copy of the paper, blueprint and Lean documentation.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean -DwarningAsError=true Check.lean
leanblueprint all
python3 blueprint/graphs.py
(cd docbuild && lake build Tom41:docs)
mkdir -p site
cp website/index.html site/
cp paper/paper.pdf site/
cp blueprint/print/print.pdf site/blueprint.pdf
for pair in "blueprint/web blueprint" "blueprint/graphs graphs" "docbuild/.lake/build/doc docs"; do
  read -r src dest <<< "$pair"
  mkdir -p "site/$dest"
  cp -R "$src/." "site/$dest/"
done
test -s site/blueprint/dep_graph_document.html
test -s site/docs/Tom41/Main.html
test -s site/docs/find/index.html
