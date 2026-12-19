"""Build and check the complete list of explicit project declarations."""
import hashlib
from pathlib import Path
import re
import subprocess
import sys

sources = sorted(Path("Housing").glob("*.lean")) + [Path("Housing.lean")]
entries = []
banned = ("sor"+"ry", "ad"+"mit", "axi"+"om", "native_"+"decide",
          "un"+"safe", "opa"+"que", "implemented"+"_by", "ex"+"tern")
for src in sources:
    code = src.read_text()
    if re.search(r"\b(" + "|".join(banned) + r")\b", code):
        raise ValueError(src)
    entries.extend(re.findall(r"^(?:noncomputable )?(theorem|abbrev|def|structure) ([\w.]+)", code, re.M))
entries += [("projection", "Run.same"), ("projection", "Run.best"),
            ("local", "chain.priorityBase")]
names = ["Housing." + name for _, name in entries]
commands = "import Housing\n\n" + "".join(f"#print axioms {x}\n" for x in names)
if sys.argv[1:] == ["generate"]:
    Path("Audit.lean").write_text(commands)
    sys.exit(0)
assert Path("Audit.lean").read_text() == commands
report = Path("axioms.txt").read_text()
pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
rows = re.findall(pattern, report)
assert [name for name, _ in rows] == names and not re.sub(pattern, "", report).strip()
used = {s.strip() for _, data in rows for s in data.split(",") if s.strip()}
assert used <= {"propext", "Classical.choice", "Quot.sound"}
thms = sum(kind == "theorem" for kind, _ in entries)
print(f"{thms} theorems, {len(names)} audited declarations. Dependencies {sorted(used)}")
assert Path("verification.txt").read_text().endswith("PASS\n")
paths = sources + [Path(name) for name in """
.gitignore Audit.lean README.md assumptions.tsv audit.py axioms.txt build.sh
lake-manifest.json lakefile.toml lean-toolchain main.pdf main.tex reproduce.sh verification.txt verify.py
""".split()]
info = subprocess.check_output(["pdfinfo","main.pdf"], text=True)
pages = int(re.search(r"Pages:\s*(\d+)", info)[1])
assert 11 <= pages <= 14
print(f"PDF pages {pages}")
private = re.compile(r"/ho" + r"me/|/Us" + r"ers/|[\w.+-]+@[\w.-]+\.[a-z]{2,}|"
                     + "d-"+"0785|si"+"cloud", re.I)
for path in paths:
    data = path.read_bytes().decode("latin1")
    if path.suffix == ".pdf":
        data += info + subprocess.check_output(["pdftotext",str(path),"-"],text=True)
    if private.search(data):
        raise ValueError(f"Privacy check failed in {path}")
Path("SHA256SUMS.txt").write_text("".join(
    f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p}\n" for p in sorted(paths)))
