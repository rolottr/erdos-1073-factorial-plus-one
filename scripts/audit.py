"""Verify the statement text and audit every named declaration in Support."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


PIN = "afa871bc41c37d66121cea679f4e2c3553ac5e7a"
BASE = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{PIN}/"
SOURCE = Path("Support.lean").read_text(encoding="utf-8")


def fetch(path, digest):
    data = subprocess.check_output(
        ["curl", "-fsSL", "--retry", "3", "--max-time", "60", BASE + path]
    )
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Unexpected upstream content in {path}")
    return data.decode("utf-8")


def section(text, start, end):
    if text.count(start) != 1:
        raise SystemExit(f"Expected a single {start!r}")
    body = text.split(start)[1]
    if end not in body:
        raise SystemExit(f"Missing delimiter after {start!r}")
    return body.split(end, 1)[0]


def check_source():
    banned = re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b", SOURCE)
    if banned:
        raise SystemExit(f"Forbidden Lean construct {banned.group()}")
    problem = fetch(
        "FormalConjectures/ErdosProblems/1073.lean",
        "479680f7190f754bc7499556d66dc6c5e8bcf41f69e29f1d5fd33fd55484b0ad",
    )
    composite = fetch(
        "FormalConjecturesForMathlib/Data/Nat/Prime/Composite.lean",
        "2863dd196d1207569df4557a1f504e6bfb538a7c82b1955529b4a312f0f7106e",
    )
    for ref, header in [(problem, "noncomputable def A "), (composite, "abbrev Nat.Composite ")]:
        if section(SOURCE, header, "\n\n") != section(ref, header, "\n"):
            raise SystemExit(f"Upstream mismatch for {header}")
    target = section(SOURCE, "def Target : Prop :=\n", "\n\n")
    if target != section(problem, "theorem erdos_1073 :\n", " := by"):
        raise SystemExit("Upstream mismatch for Target")
    print(f"Exact match for Nat.Composite, A and Target at {PIN}")


def check_axioms():
    manifest = json.loads(Path("lake-manifest.json").read_text())
    for package in manifest["packages"]:
        directory = Path(manifest["packagesDir"]) / package["name"]
        commit = subprocess.check_output(
            ["git", "-C", directory, "rev-parse", "HEAD"], text=True
        ).strip()
        if commit != package["rev"]:
            raise SystemExit(f"Dependency mismatch in {directory}")
    print(f"Matched {len(manifest['packages'])} dependency revisions")

    items = re.findall(r"^(?:noncomputable )?(theorem|def|abbrev) ([\w.]+)", SOURCE, re.M)
    names = [name if name.startswith("Nat.") else "Erdos1073." + name for _, name in items]
    if len(set(names)) != 62 or sum(kind == "theorem" for kind, _ in items) != 42:
        raise SystemExit("Unexpected declaration inventory")
    commands = "import Support\n" + "".join(f"#print axioms {n}\n" for n in names)
    report = subprocess.check_output(["lake", "env", "lean", "--stdin"], input=commands, text=True)
    print(report, end="")
    lines = report.splitlines()
    if len(lines) != len(names):
        raise SystemExit("Incomplete or unexpected axiom output")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name, line in zip(names, lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(rf"'{re.escape(name)}' depends on axioms: \[([^\]]+)\]", line)
        if not match or not set(match[1].split(", ")) <= allowed:
            raise SystemExit(f"Unexpected axiom output for {name}")
    print(f"Axiom check passed for {len(names)} declarations")


if __name__ == "__main__":
    {"source": check_source, "axioms": check_axioms}[sys.argv[1]]()
