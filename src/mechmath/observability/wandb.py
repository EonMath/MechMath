"""Weights & Biases helpers for proof-tree visualizations."""

import html
import os
import time

import wandb

from mechmath.models.proof_frame import ProofFrame

COLOR_MAP = {
    "success": "green",
    "failed": "red",
    "cancelled": "orange",
    "pending": "gray",
    "waiting": "gray",
}


def render_tree(nodes):
    """Render proof-tree nodes as HTML lines."""
    lines = []

    def _render(nid, prefix, is_last, is_root=False):
        node = nodes[nid]
        color = COLOR_MAP.get(node["state"], "black")
        id_text_raw = node["id"].split("--", 1)[-1]
        id_text = html.escape(id_text_raw)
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

    for i, r in enumerate(nodes):
        _render(r, "", 1, is_root=True)
        break
    return "\n".join(lines)


def make_html(tree_html, title):
    """Wrap proof-tree HTML in a standalone document."""
    return f"""<!doctype html>
<html>
<head>
<meta charset="utf-8" />
<title>{html.escape(title)}</title>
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


class TreeLogger:
    """Log proof-tree progress and final proofs to W&B."""

    def __init__(
        self,
        project: str = "",
        name: str = "",
        output_dir: str = "",
        group: str | None = None,
        reinit: bool = True,
    ):
        """Create a W&B run and initialize proof-tree tables.

        ``group`` lets multiple per-problem runs share a parent group in the
        W&B UI (e.g. ``group=task_name``, ``name=problem_name``). ``reinit``
        forces ``wandb.init`` to create a fresh run when an outer run is
        already active.
        """
        self.project = project
        self.name = name
        self.run = wandb.init(
            project=project, name=name, group=group, reinit=reinit
        )
        self.start_time = time.time()
        self.proof_table = {}
        self.output_dir = output_dir

    def register_root_pf(self, root_pf: ProofFrame):
        """Register W&B metrics and tables for a root proof frame."""
        self.proof_table[root_pf._uid()] = wandb.Table(
            columns=["Node", "State", "Proof", "Children"], log_mode="MUTABLE"
        )
        self.run.define_metric(f"{root_pf._uid()}/node_status/success")
        self.run.define_metric(f"{root_pf._uid()}/node_status/pending")
        self.run.define_metric(f"{root_pf._uid()}/node_status/waiting")
        self.run.define_metric(f"{root_pf._uid()}/node_status/total")
        self.run.define_metric(f"{root_pf._uid()}/time")
        self.run.define_metric(
            f"{root_pf._uid()}/node_status/*", step_metric=f"{root_pf._uid()}/time"
        )

    def log_final_proof(self, root_pf: ProofFrame, pf: ProofFrame):
        """Log a successful final proof for a root proof frame."""
        if root_pf._uid() not in self.proof_table:
            self.register_root_pf(root_pf)

        proof_table = self.proof_table[root_pf._uid()]
        proof_table.add_data(
            pf._uid(),
            pf.check_state(),
            pf.proof.code,
            [child._uid() for child in pf.children],
        )
        self.run.log({f"{root_pf._uid()}/final_proofs": proof_table})

    def log_tree_snapshot(self, root_pf: ProofFrame):
        """Log the current proof tree status and HTML visualization."""
        pf_queue = [root_pf]
        count = 0
        pending = 0
        success = 0
        waiting = 0

        # collect items for HTML tree generation
        nodes = {}

        while len(pf_queue) > 0:
            pf = pf_queue.pop(0)
            pf_queue.extend(pf.children)
            if pf.check_state() == "pending":
                pending += 1
            elif pf.check_state() == "success":
                success += 1
            elif pf.check_state() == "waiting":
                waiting += 1
            # record node for tree rendering
            nodes[pf._uid()] = {
                "id": pf._uid(),
                "state": pf.check_state(),
                "parent": pf.parent._uid() if pf.parent else None,
                "children": [child._uid() for child in pf.children],
            }
            count += 1

        log_data = {
            f"{root_pf._uid()}/node_status/total": count,
            f"{root_pf._uid()}/node_status/pending": pending,
            f"{root_pf._uid()}/node_status/success": success,
            f"{root_pf._uid()}/node_status/waiting": waiting,
            f"{root_pf._uid()}/time": (time.time() - self.start_time) / 60.0,
        }

        # generate HTML tree and write to output directory
        for nid in nodes:
            nodes[nid]["children"].sort()

        tree_html = render_tree(nodes)
        html_doc = make_html(tree_html, f"Tree view of {root_pf._uid()}")
        # Prefer the per-problem subdir under output_dir (root_pf._uid() is the
        # problem name for top-level frames). Fall back to output_dir directly
        # if that subdir doesn't exist (e.g. non-root pf or unusual layouts).
        prob_subdir = os.path.join(self.output_dir, root_pf._uid())
        target_dir = prob_subdir if os.path.isdir(prob_subdir) else self.output_dir
        out_path = os.path.join(target_dir, f"{root_pf._uid()}_tree.html")
        with open(out_path, "w", encoding="utf-8") as fh:
            fh.write(html_doc)
        # try to also log HTML to wandb as a convenience (best-effort)
        try:
            self.run.log({f"{root_pf._uid()}/tree_html": wandb.Html(html_doc)})
        except Exception:
            pass

        self.run.log(log_data)

    def finish(self):
        """Finish the active W&B run."""
        if self.run:
            self.run.finish()
