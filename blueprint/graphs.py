"""Run after lake build. Set GRAPH_ARCHIVES to a directory of <name>-<commit>.zip files for offline use."""
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
from shutil import copyfile
from subprocess import check_output, run
from tempfile import TemporaryDirectory
from zipfile import ZipFile

import pygraphviz as gv

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "blueprint" / "graphs"


def unpack(name, commit, digest, tmp):
    folder = f"{name}-{commit}"
    if "GRAPH_ARCHIVES" in os.environ:
        data = (Path(os.environ["GRAPH_ARCHIVES"]) / (folder + ".zip")).read_bytes()
    else:
        url = f"https://codeload.github.com/PierreSenellart/{name}/zip/{commit}"
        data = check_output(["curl", "-fsSL", "--proto", "=https", "--retry", "2", url])
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Source archive checksum mismatch for {folder}")
    with ZipFile(BytesIO(data)) as archive:
        archive.extractall(tmp)
    return tmp / folder


def render(stem):
    graph = gv.AGraph(str(OUT / f"{stem}.dot"))
    graph.draw(str(OUT / f"{stem}.svg"), prog="dot")
    print(f"{stem}: {len(graph)} nodes, {graph.number_of_edges()} edges")


def paper(tmp):
    package = unpack("proofgraph", "e76af3abd54c0ace534d05ef399feb54e03b225b",
                     "91068218980d3ee65f8c46a7f9c0cb6f78c51ef94a33a20d3513d145afa423af", tmp)
    copyfile(package / "proofgraph.sty", tmp / "proofgraph.sty")
    source = (ROOT / "paper/paper.tex").read_text(encoding="utf-8")
    marker = r"\newtheorem{theorem}"
    if source.count(marker) != 1:
        raise ValueError("Check the location of the theorem declarations in paper.tex")
    for stem, statements in [("proofs", "false"), ("citations", "true")]:
        hook = rf"\usepackage[statements={statements}]{{proofgraph}}"
        tex = tmp / f"{stem}.tex"
        tex.write_text(source.replace(marker, hook + "\n" + marker), encoding="utf-8")
        for _ in range(3):
            run(["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=batchmode",
                 tex.name], cwd=tmp, check=True)
        for suffix in (".dot", "-proofgraph.map"):
            copyfile(tmp / (stem + suffix), OUT / (stem + suffix))
        render(stem)


def lean(tmp):
    tool = unpack("result-graph", "2ee55ff6e521eabe71ecddac797e12f64448a5b6",
                  "71c871562323522a1e96b6b11263893930478ebd22dfe8826397fb2bb88586f3", tmp)
    # The extractor must read .olean files with the project's own toolchain.
    copyfile(ROOT / "lean-toolchain", tool / "lean-toolchain")
    run(["lake", "build"], cwd=tool, check=True)
    exe = tool / ".lake/build/bin/result-graph"
    run(["lake", "env", exe, "--root", "Tom41", "--json", OUT / "lean.json", "--stats"],
        cwd=ROOT, check=True)
    # Keep the complete project graph in JSON and render a small proof neighbourhood.
    run([exe, "--from-json", OUT / "lean.json", "--decl", "Tom41.conjecture41", "--spine",
         "--no-statements", "--depth", "3", "--max-nodes", "0", "--dot", OUT / "conjecture41.dot"],
        cwd=ROOT, check=True)
    render("conjecture41")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    with TemporaryDirectory() as work:
        paper(Path(work))
        lean(Path(work))
