#!/usr/bin/env python3
"""Convert proof-frame JSONL records into a simple HTML tree view."""

import argparse
import html
import json
from collections import defaultdict

COLOR_MAP = {
    "success": "green",
    "failed": "red",
    "cancelled": "orange",
    "pending": "gray",
    "waiting": "gray",
}


def detect_parent(obj):
    """Return the parent id from known fields or id naming convention."""
    # check common parent keys
    for k in ("parent", "parent_id", "parentId", "_parent"):
        if k in obj and obj[k]:
            return obj[k]
    # fallback: use id pattern with -- as separator
    idv = obj.get("id")
    if not idv or "--" not in idv:
        return None
    return idv.rsplit("--", 1)[0]


def build_tree(items):
    """Build node and root mappings from flat JSONL records."""
    nodes = {}
    children = defaultdict(list)
    for obj in items:
        nid = obj.get("id")
        if not nid:
            continue
        nodes[nid] = {
            "id": nid,
            "proof": obj.get("proof", ""),
            "state": (obj.get("state") or "").lower(),
            "raw": obj,
        }
    for nid, node in nodes.items():
        parent = None
        parent = detect_parent(node["raw"])
        if parent and parent in nodes:
            children[parent].append(nid)
            nodes[nid]["parent"] = parent
        else:
            nodes[nid]["parent"] = None
    # attach children lists
    for nid in nodes:
        nodes[nid]["children"] = children.get(nid, [])
    # find roots
    roots = [nid for nid, n in nodes.items() if not n["parent"]]
    # sort for stable output
    roots.sort()
    for nid in nodes:
        nodes[nid]["children"].sort()
    return nodes, roots


def escape(s):
    """HTML-escape a value for display."""
    return html.escape(s)


def render_tree(nodes, roots):
    """Render tree nodes as HTML-safe monospace lines."""
    lines = []

    def _render(nid, prefix, is_last, is_root=False):
        node = nodes[nid]
        color = COLOR_MAP.get(node["state"], "black")
        id_text_raw = node["id"].split("--", 1)[-1]
        id_text = escape(id_text_raw)
        if not is_root:
            connector = "└─ " if is_last else "├─ "
            lines.append(
                prefix
                + connector
                + f'<span style="color:{color}; font-weight:400">{id_text}</span>'
            )
        else:
            lines.append(
                f'<span style="color:{color}; font-weight:600; font-size: larger">{id_text}</span>'  # noqa: E501
            )
        child_count = len(node["children"])
        for i, cid in enumerate(node["children"]):
            last = i == child_count - 1
            new_prefix = prefix + ("   " if is_last else "│  ")
            _render(cid, new_prefix, last)

    for i, r in enumerate(roots):
        _render(r, "", i == len(roots) - 1, is_root=True)
    return "\n".join(lines)


def make_html(tree_html, title):
    """Wrap rendered tree HTML in a standalone document."""
    return f"""
<!doctype html>
<html>
<head>
<meta charset="utf-8" />
<title>{escape(title)}</title>
<style>
body {{ font-family: monospace, ui-monospace, SFMono-Regular, Menlo, Monaco, 'Roboto Mono', 'Noto Mono', monospace; }}
pre {{ white-space: pre-wrap; }}
.proof {{ color: #444; }}
</style>
</head>
<body>
<pre>
{tree_html}
</pre>
</body>
</html>
"""  # noqa: E501


def load_jsonl(path):
    """Load valid JSON objects from a JSONL file."""
    items = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                items.append(json.loads(line))
            except Exception:
                # ignore malformed lines
                continue
    return items


def main():
    """Run the command-line converter."""
    p = argparse.ArgumentParser(description="Convert jsonl nodes to ASCII-tree HTML")
    p.add_argument("input", help="input jsonl file")
    p.add_argument("-o", "--output", help="output html file (default: input + .html)")
    args = p.parse_args()

    inp = args.input
    out = args.output or (inp + ".html")
    items = load_jsonl(inp)
    nodes, roots = build_tree(items)
    tree_html = render_tree(nodes, roots)
    html_doc = make_html(tree_html, f"Tree view of {inp}")
    with open(out, "w", encoding="utf-8") as f:
        f.write(html_doc)
    print("Wrote", out)


if __name__ == "__main__":
    main()
