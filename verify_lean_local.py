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
import sys
from audit_axioms import MODULES, declared_count, parse_audit

ROOT = Path(__file__).resolve().parent
INPUT_BRIDGE_MODULES = ["OntologyInputBridge", "OntologyInputBridgeRegression",
                        "OntologyInputBridgeIntegration", "OntologyInputBridgeRuntime",
                        "OntologyInputBridgeAudit"]

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--upstream-root", required=True, type=Path)
    ap.add_argument("--lean", default="lean")
    ap.add_argument("--output", required=True, type=Path)
    ap.add_argument("--input-bridge", action="store_true",
                    help="Include independent source checking, integration and runtime diagnostics")
    args = ap.parse_args()
    modules = MODULES + (INPUT_BRIDGE_MODULES if args.input_bridge else [])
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
        new_paths = {m+".lean" for m in modules}
        for name in new_paths:
            source_dir = ROOT/"input_bridge"/"lean" if name.removesuffix(".lean") in INPUT_BRIDGE_MODULES else ROOT
            files[name] = (source_dir/name).read_bytes()
        for name, data in files.items():
            p = d/name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        env = os.environ | {"LEAN_PATH": str(d)}
        done = set()
        constant_audit = {}
        unsafe_excluded = {}
        runtime = None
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
            if name == "OntologyInputBridgeAudit.lean":
                if "ALL_NEW_SAFE_CONSTANTS_STANDARD_AXIOMS_ONLY" not in run.stdout:
                    raise ValueError("Missing full safe-constant audit")
                constant_audit.update({m:int(c) for m,c in re.findall(r"AUDITED_SAFE_CONSTANTS (\S+): (\d+)", run.stdout)})
                unsafe_excluded.update({m:int(c) for m,c in re.findall(r"EXCLUDED_UNSAFE_CONSTANTS (\S+): (\d+)", run.stdout)})
                expected = set(INPUT_BRIDGE_MODULES) - {"OntologyInputBridgeAudit"}
                if set(constant_audit) != expected or set(unsafe_excluded) != expected:
                    raise ValueError("Incomplete safe-constant audit")
            done.add(name)
        for name in ["BeaconFiniteClosure.lean"] + [m+".lean" for m in modules]:
            build(name)
        if done != set(files):
            raise ValueError(f"Unbuilt sources: {set(files)-done}")
        if args.input_bridge:
            fixtures = d/"runtime_fixtures"
            gen = subprocess.check_output([sys.executable, str(ROOT/"input_bridge"/"make_runtime_fixtures.py"),
                                           "--output", str(fixtures)], text=True)
            diagnostic = subprocess.check_output([compiler, "-DwarningAsError=true", "--run",
                                                  "OntologyInputBridgeRuntime.lean", str(fixtures)],
                                                 cwd=d, env=env, text=True)
            expected = "LEAN_RUNTIME_PASS accepted=260 rejected=44 assignment_truth_vectors=4331"
            if diagnostic.strip() != expected:
                raise ValueError("Unexpected input bridge regression result: " + diagnostic)
            if sum(map(len,reports.values())) != 107 or sum(map(len,upstream_audits.values())) != 33:
                raise ValueError("Expected 107 repository and 33 upstream declared axiom reports")
            if sum(constant_audit.values()) != 276:
                raise ValueError("Expected 276 safe constants in new modules")
            runtime = {"accepted":260,"rejected":44,"assignment_truth_vectors":4331,
                       "fixture_sha256":{p.name:sha256(p.read_bytes()) for p in sorted(fixtures.iterdir()) if p.is_file()}}
            transcript.extend(["\n=== Input bridge runtime ===", gen.rstrip(), diagnostic.rstrip(), "PASS"])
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
    if args.input_bridge:
        result.update({"input_bridge":{"general_theorems":8,"kernel_regressions":25,
             "safe_constant_audit":constant_audit,"unsafe_compiler_constants_excluded":unsafe_excluded,
             "runtime_diagnostics":runtime},
             "compiled_source_modules":len(done),
             "input_bridge_source_sha256":{str(p.relative_to(ROOT)):sha256(p.read_bytes())
               for p in sorted((ROOT/"input_bridge").rglob("*"))
               if p.is_file() and p.suffix in {".py",".lean"}}})
    (out/"LEAN_AUDIT.txt").write_text("\n".join(transcript)+"\n")
    (out/"LEAN_VERIFICATION.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("PASS:",result["new_declared_axiom_reports"],"new-package and",result["upstream_declared_axiom_reports"],"upstream axiom reports")

if __name__ == "__main__":
    main()
