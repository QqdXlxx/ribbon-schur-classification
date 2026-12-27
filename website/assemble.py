"""Package the local and Pages editions from the same checked build."""
import hashlib
import io
import tarfile
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from markdown_it import MarkdownIt

from prerender import publish as render_graph

ROOT = Path(__file__).resolve().parents[1]
MATHJAX = "https://registry.npmjs.org/mathjax/-/mathjax-3.2.2.tgz"
DIGEST = "a4354ff94fd868aea0cc6eaaa79a57fda0588646fc46ee3700a349ee0a11cbe6"
ADAPTED = "<!-- Adapted by the ribbon Schur project to use local scripts and fonts. -->"


def local_assets(site):
    js = site / "blueprint/js/tex-svg-full.js"
    cached = ROOT / ".lake/tex-svg-full-3.2.2.js"
    if not cached.is_file() or hashlib.sha256(cached.read_bytes()).hexdigest() != DIGEST:
        archive = subprocess.check_output(["curl", "--proto", "=https", "-fsSL", "--retry", "3", MATHJAX])
        if hashlib.sha256(archive).hexdigest() != "1b9c0a1c44df864e915690558e72adb9cc5203360daefd385084ced3b6c64c09":
            raise ValueError("Unexpected MathJax 3.2.2 archive")
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as package:
            data = package.extractfile("package/es5/tex-svg-full.js").read()
        if hashlib.sha256(data).hexdigest() != DIGEST:
            raise ValueError("Unexpected MathJax 3.2.2 bundle")
        cached.write_bytes(data)
    shutil.copyfile(cached, js)
    for page in site.rglob("*.html"):
        src = page.read_text(encoding="utf-8")
        text = re.sub(r'<script [^>]*src="https://cdnjs\.cloudflare\.com/polyfill/[^"]*"></script>', "", src)
        text = re.sub(r'https://cdn\.jsdelivr\.net/npm/mathjax@3/es5/tex-(?:mml-)?chtml\.js',
                      os.path.relpath(js, page.parent), text)
        if re.search(r'<script[^>]+src="https?://', text):
            raise ValueError(f"Unexpected remote script in {page}")
        if text != src:
            page.write_text(text.replace("<head>", "<head>" + ADAPTED, 1), encoding="utf-8")
    css = site / "docs/style.css"
    text = re.sub(r"(?m)^@import url\('https://cdnjs\.cloudflare\.com/.*?\);", "",
                  css.read_text(encoding="utf-8"))
    text = text.replace("'Lato Medium'", "'Lato Medium', system-ui, sans-serif")
    css.write_text("/* Adapted by the ribbon Schur project to use local fonts. */\n" + text, encoding="utf-8")


def add_notices(site):
    shutil.copytree(ROOT / "third-party", site / "third-party")
    for name in ("CITATION.bib", "CITATION.cff"):
        shutil.copyfile(ROOT / name, site / name)
    md = MarkdownIt("commonmark", {"html": False}).enable("table")
    for name in ("THIRD_PARTY", "LICENSING", "CHANGELOG"):
        source = ROOT / (name + ".md")
        shutil.copyfile(source, site / source.name)
        body = md.render(source.read_text(encoding="utf-8"))
        body = body.replace('href="THIRD_PARTY.md"', 'href="THIRD_PARTY.html"')
        title = body.split("</h1>", 1)[0].split("<h1>")[-1]
        html = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} · Ribbon Schur functions</title>
<link rel="stylesheet" href="site.css"></head>
<body><main><a href="index.html">← Project home</a>{body}</main></body></html>"""
        (site / (name + ".html")).write_text(html, encoding="utf-8")


def verify(site):
    for name in ("index.html", "paper.pdf", "blueprint.pdf", "blueprint/dep_graph_document.html",
                 "docs/find/index.html", "docs/Tom41/Main.html", "graphs/lean.json",
                 "graphs/proofs.svg", "graphs/citations.svg", "graphs/conjecture41.svg",
                 "third-party/NOTICE.txt", "third-party/Apache-2.0.txt"):
        if not (site / name).stat().st_size:
            raise ValueError(f"Empty file {name}")
    if any(site.rglob("*.wasm")):
        raise ValueError("Unexpected WebAssembly in the website")
    docs = "".join(p.read_text(encoding="utf-8") for p in (site / "docs/Tom41").rglob("*.html"))
    names = set((ROOT / "blueprint/lean_decls").read_text(encoding="utf-8").splitlines())
    missing = sorted(n for n in names if f'id="{n}"' not in docs)
    if "Tom41.conjecture41" not in names or missing:
        raise ValueError(f"Unresolved Lean document anchors: {missing}")
    print(f"Verified {len(names)} Lean anchors and the site assets.")


def build():
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        stage = Path(tmp) / "site"
        stage.mkdir()
        for src, dst in (("website/index.html", "index.html"), ("website/site.css", "site.css"),
                         ("paper/paper.pdf", "paper.pdf"), ("blueprint/print/print.pdf", "blueprint.pdf")):
            shutil.copyfile(ROOT / src, stage / dst)
        for src, dst in (("blueprint/web", "blueprint"), ("blueprint/graphs", "graphs"),
                         ("docbuild/.lake/build/doc", "docs")):
            shutil.copytree(ROOT / src, stage / dst, ignore=shutil.ignore_patterns(".DS_Store"))
        render_graph(stage / "blueprint")
        local_assets(stage)
        add_notices(stage)
        verify(stage)
        target = ROOT / "site"
        if target.exists():
            if target.is_symlink() or not (target / "blueprint/dep_graph_document.html").is_file():
                raise ValueError("Refusing to replace an unrecognized site directory")
            target.rename(Path(tmp) / "previous-site")
        stage.rename(target)


if __name__ == "__main__":
    build()
