"""Reproducible, offline, isolated Lean 4.19.0 check against exact pinned source bytes.

Populate --upstream-root from the repository/ref/path entries in UPSTREAM_FILES.json.
Use the directory structure specified by path, merging the two repositories.
Do not copy .olean files: this script compiles every dependency from source.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from audit_axioms import MODULES, declared_count, parse_audit

ROOT = Path(__file__).resolve().parent

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--upstream-root", required=True, type=Path)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--output", required=True, type=Path)
    args = ap.parse_args()
    compiler = shutil.which(args.lean)
    if compiler is None:
        raise SystemExit("Lean executable not found")
    version = subprocess.check_output([compiler, "--version"], text=True).strip()
    if not re.search(r"\bversion 4\.19\.0\b", version):
        raise SystemExit("Exact Lean 4.19.0 required: " + version)
    manifest = json.loads((ROOT/"UPSTREAM_FILES.json").read_text())
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    transcript = [version, "Compile every module with lean -DwarningAsError=true -o MODULE.olean MODULE.lean"]
    reports = {}
    upstream_audits = {}
    with tempfile.TemporaryDirectory(prefix="ontology-lean-audit-") as tmp:
        d = Path(tmp)
        files = {}
        for entry in manifest:
            name = entry["path"]
            data = (args.upstream_root/name).read_bytes()
            if git_blob(data) != entry["sha"]:
                raise ValueError(f"Wrong Git blob: {name}")
            files[name] = data
        new_paths = {m+".lean" for m in MODULES}
        for name in new_paths:
            files[name] = (ROOT/name).read_bytes()
        for name, data in files.items():
            p = d/name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        env = os.environ | {"LEAN_PATH": str(d)}
        done = set()
        def build(name):
            if name in done:
                return
            source = files[name].decode()
            for imp in re.findall(r"^import\s+(\S+)", source, re.M):
                dep = imp.replace(".", "/") + ".lean"
                if dep in files:
                    build(dep)
            print("Building",name,flush=True)
            run = subprocess.run([compiler,"-DwarningAsError=true","-o",str(Path(name).with_suffix(".olean")),name],
                                 cwd=d,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if run.returncode:
                raise RuntimeError(name+"\n"+run.stdout)
            audit = parse_audit(run.stdout,declared_count(source))
            (reports if name in new_paths else upstream_audits)[name] = audit
            transcript.extend([f"\n=== {name} ===",run.stdout.rstrip(),"PASS"])
            done.add(name)
        for name in ["BeaconFiniteClosure.lean"] + [m+".lean" for m in MODULES]:
            build(name)
        if done != set(files):
            raise ValueError(f"Unbuilt sources: {set(files)-done}")
    result = {
        "status":"PASS",
        "lean_version":version,
        "build":"isolated source compilation, warnings as errors, no cached .olean",
        "upstream_files_verified":len(manifest),
        "upstream_pins":manifest,
        "new_module_count":len(reports),
        "new_declared_axiom_reports":sum(map(len,reports.values())),
        "upstream_declared_axiom_reports":sum(map(len,upstream_audits.values())),
        "allowed_axioms":["Classical.choice","Quot.sound","propext"],
        "source_sha256":{name:sha256(files[name]) for name in sorted(new_paths)},
        "module_axioms":reports,
        "remote_ci":"NOT_RUN"
    }
    (out/"LEAN_AUDIT.txt").write_text("\n".join(transcript)+"\n")
    (out/"LEAN_VERIFICATION.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("PASS:",result["new_declared_axiom_reports"],"new-package and",result["upstream_declared_axiom_reports"],"upstream axiom reports")

if __name__ == "__main__":
    main()
