"""Render the Lean Blueprint graph at build time. Run on a copy of blueprint/web."""

from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET

import pygraphviz as gv


OMIT = ("hpcc.min.js", "d3-graphviz.js", "graphvizlib.wasm", "expatlib.wasm")
EMPTY = '<div id="graph"></div>'
SVG = "{http://www.w3.org/2000/svg}"
# The outer group receives pan and zoom. Graphviz's original transform stays intact.
ZOOM = """// Lean Blueprint page modified for a build-time Graphviz layout.
const canvas = d3.select("#graph > svg");
const viewport = canvas.select("#viewport");
canvas.call(d3.zoom().scaleExtent([0.1, 10]).interpolate(d3.interpolate)
    .on("zoom", () => viewport.attr("transform", d3.event.transform)));
document.addEventListener("DOMContentLoaded", interactive);
"""


def layout(dot, page):
    graph = gv.AGraph(string=dot)
    root = ET.fromstring(graph.draw(format="svg", prog="dot"))
    nodes = root.findall(f".//{SVG}g[@class='node']")
    labels = {node.findtext(SVG + "title") for node in nodes}
    modals = set(re.findall(r'class="dep-modal-container" id="([^"]+)_modal"', page))
    edges = root.findall(f".//{SVG}g[@class='edge']")
    if not labels or labels != modals or len(nodes) != len(graph) or len(edges) != graph.number_of_edges():
        raise ValueError("Graphviz output does not match the blueprint nodes, edges or popups")
    ET.register_namespace("", SVG[1:-1])
    root.set("width", "100%")
    root.set("height", "100%")
    viewport = ET.Element(SVG + "g", id="viewport")
    viewport.extend(root)
    root[:] = [viewport]
    print(f"Blueprint graph: {len(nodes)} nodes, {len(edges)} edges")
    return ET.tostring(root, encoding="unicode")


def publish(folder):
    path = folder / "dep_graph_document.html"
    page = path.read_text(encoding="utf-8")
    if ZOOM not in page:
        # Match the renderer in plastexdepgraph 0.0.5. Keep its interactive()
        # function and the original statement, legend and link markup.
        renderer = re.search(
            r'const graphContainer = d3.select\("#graph"\);.*?\.renderDot\(`([^`]+)`\)'
            r'\s*\.on\("end", interactive\);', page, re.S)
        if not renderer or page.count(EMPTY) != 1 or "function interactive()" not in page:
            raise ValueError("Unexpected Lean Blueprint graph template")
        svg = layout(renderer[1], page)
        page = page[:renderer.start()] + ZOOM + page[renderer.end():]
        page = page.replace(EMPTY, f'<div id="graph">{svg}</div>')
        for script in OMIT[:2]:
            page = page.replace(f'<script src="js/{script}"></script>', "")
    if 'id="viewport"' not in page or any(name in page for name in OMIT):
        raise ValueError("Incomplete static graph or leftover renderer references")
    for other in folder.glob("*.html"):
        if other != path and any(name in other.read_text(encoding="utf-8") for name in OMIT):
            raise ValueError(f"{other} still needs the browser renderer")
    path.write_text(page, encoding="utf-8")
    for name in OMIT:
        (folder / "js" / name).unlink(missing_ok=True)


if __name__ == "__main__":
    publish(Path(sys.argv[1]))
