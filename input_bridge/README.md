# Independent OWL source assurance

This directory implements an independent certificate-style checker for the existing restricted OWL TBox. It reuses the repository's typed OWL semantics and goal-relative verifier. It does not replace the original Python parser or introduce a second formal semantics.

## What is new

- `lean/OntologyInputBridge.lean`: seven general theorems for the declared source reconstruction relation, accepted syntax witness and typed compilation, including reuse of `owl_evidence_projection_exact`.
- `lean/OntologyInputBridgeRegression.lean`: nineteen closed kernel regressions (six accepted sources, six compiled AST equalities, seven rejected checks).
- `lean/OntologyInputBridgeIntegration.lean`: the general theorem `verifyWithSource_sound` and six closed kernel checks using the existing verdict and packet checker. An AND-to-OR alteration changes HOLD to an incorrect PASS for the zero-input goal; an altered witness and a packet for a different TBox are rejected.
- `lean/OntologyInputBridgeRuntime.lean`: diagnostic JSON/file adapter; the original source and its proposed certificate are provided separately. Indices are checked before constructing `Fin n`.
- `lean/OntologyInputBridgeAudit.lean`: audit of safe constants in the four new target modules, beyond explicit `#print axioms` reports.

The Python scripts are independent checking and reproducible test infrastructure. They use the existing root `owl_fragment.py` and `data/*.ofn` directly, not copies. `check_file.py` is a diagnostic CLI and never issues an assurance PASS. The runtime corpus is generated from the three published documents, seven boundary documents, 250 seeded documents and 44 invalid source/witness pairs. The 304 source documents and their manifest are not committed.

## Reproduce

From the repository root:

```bash
python3 -u input_bridge/tests/test_bridge.py
python3 input_bridge/make_lean_fixtures.py --check
python3 input_bridge/check_file.py data/A.ofn
lake build --wfail
```

After preparing the pinned upstream sources as described in the [root README](../README.md#reproduce):

```bash
python3 verify_lean_local.py --upstream-root /tmp/ontology-upstream \
  --output /tmp/ontology-input-audit --lean "$(elan which lean)" --input-bridge
```

No generated corpus, audit transcript, dependency checkout or project compiled artifact is committed. The audit compiles the exact pinned sources and all modules in a fresh temporary directory. It validates the full runtime diagnostic counts and writes a machine-readable verification report. The original command without `--input-bridge` retains the baseline audit behavior.

To inspect the executable diagnostic alone after building:

```bash
tmp="$(mktemp -d)"
python3 input_bridge/make_runtime_fixtures.py --output "$tmp"
lake env lean --run input_bridge/lean/OntologyInputBridgeRuntime.lean "$tmp"
rm -rf "$tmp"
```

## Evidence and boundary

The [local verification snapshot](LEAN_VERIFICATION.json) records 20 source modules, 140 declared axiom audits (107 repository, 33 upstream), 276 additional safe-constant audits (unsafe compiler-stage constants counted separately), and executable comparisons: 260 accepted documents, 44 rejected inputs, 4,331 assignment truth vectors. The general theorems and closed kernel regressions are distinct from executable diagnostics. Remote CI for this extension is not implied by the local snapshot.

The checker establishes acceptance under the specified source/witness reconstruction relation: a fixed prefix, ASCII whitespace and named class expressions with a single window individual. This is not a proof of the Python parser on all inputs, the complete OWL grammar, all equivalent rewrites, the JSON/I/O implementation or source authenticity. A name-to-role/evidence/goal/version mapping, physical grounding and independently valid responsibility gates are still required. A checked TBox is not permission to act or finalize. The diagnostic adapter is not a production authorization channel.

Copyright © 2026 AI Assurance, Inc. All rights reserved. See [NOTICE](../NOTICE).
