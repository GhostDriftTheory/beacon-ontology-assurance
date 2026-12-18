"""Audit declared Lean theorem dependencies; reject missing/unexpected reports."""
import re
import sys
from pathlib import Path

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["OntologyAssurance", "OntologySemantics", "GoalMinimal",
           "OntologyLifecycle", "OntologyFixture"]

def parse_audit(text, expected):
    if re.search(r"\b(?:sorryAx|sorry|admit)\b", text):
        raise ValueError("Unproved declaration or placeholder in compiler output")
    reports = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        name, raw = match.groups()
        axioms = sorted(x.strip() for x in (raw or "").split(",") if x.strip())
        if set(axioms)-ALLOWED:
            raise ValueError(f"Unexpected axiom for {name}: {axioms}")
        if name in reports:
            raise ValueError(f"Duplicate report for {name}")
        reports[name] = axioms
    if len(reports) != expected:
        raise ValueError(f"Expected {expected} reports, got {len(reports)}")
    return reports

def declared_count(source):
    return len(re.findall(r"^\s*#print axioms\s+\S+", source, re.M))

if __name__ == "__main__":
    count = sum(declared_count(Path(f"{m}.lean").read_text()) for m in MODULES)
    reports = parse_audit(Path(sys.argv[1]).read_text(), count)
    print(f"PASS: {len(reports)} declared axiom audits; standard axioms only")
