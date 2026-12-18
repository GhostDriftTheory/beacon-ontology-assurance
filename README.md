# Beacon × Finite Closure — Ontology Assurance

[![Verify ontology bridge](https://github.com/GhostDriftTheory/beacon-ontology-assurance/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-ontology-assurance/actions/workflows/verify.yml)

**From enterprise ontology to mathematically verifiable assurance and responsibility.**

Research by **AI Assurance, Inc.** · v0.2.0 · December 18, 2026

**Lean 4.19.0 — 15 modules compiled from source, 107 declared axiom audits passed (74 in this repository, 33 upstream).** [Verification record](LEAN_VERIFICATION.json) · [Reproduce](#reproduce)

An ontology defines what an enterprise's concepts, observations and rules mean. It does not, by itself, establish which distinctions are necessary to guarantee a numerical outcome, whether that guarantee survives withdrawal of evidence, or whether an unresolved responsibility has been discharged.

This repository connects **ontology semantics**, **Beacon × Finite Closure** and the **Responsibility OS** through a machine-checked mathematical bridge. Rather than preserving every fact indiscriminately, it starts from the guarantee to be established and characterizes exactly which evidence distinctions must be preserved for the declared questions.

## Three formally verified contributions

| Contribution | What is proved |
|---|---|
| **Exact semantic reduction** | For a typed OWL 2 class-expression fragment, finite assignments capture precisely the possible memberships of the named observation individual in arbitrary-domain models, including retained evidence. |
| **Goal-relative minimality** | All four-valued answers, for every declared question and every evidence-retention context, agree **if and only if** the corresponding maximal evidence masks agree, separately for satisfying and violating possibilities. Omitting an essential maximal mask changes an answer in some context. |
| **Assurance and responsibility continuity** | Under explicit physical grounding, the reduced representation yields exact numerical verdicts using actual Beacon theorems. Checking, withdrawal, version-bound credentials, and authorized responsibility transitions compose over arbitrary finite checked runs. |

These are precise results for the stated fragment and mathematical contracts, not claims about all of OWL, all physical systems, or minimum storage or acquisition cost.

## Architecture

```mermaid
flowchart TD
    O["Ontology: meanings, constraints, evidence"] --> A["Exact finite local assignments"]
    B["Beacon numerical bound"] --> Q["Guarantee questions derived from the bound"]
    A --> P["Goal-relative maximal evidence masks"]
    Q --> P
    W["Admitted physical worlds"] --> G["Explicit two-way grounding"]
    A --> G
    G --> V["Exact four-valued numerical verdict"]
    P --> V
    V --> R["Responsibility OS: retain, transfer, or explicitly close duties"]
    E["Evidence withdrawal or context update"] --> C["Re-check against current typed context"]
    C --> A
    C --> Q
    R --> F["Finalization: PASS, no open duties, current independent gates"]
```

The connection is mathematical, not merely an API integration. The Lean bridge imports the existing foundations and uses their quantitative residual results and obligation-lineage definitions. Grounding is a separate proof obligation, not a presumed truth of the ontology.

## 1. Why the guarantee should determine the ontology's information requirements

The existing Beacon finite-grid model admits two-coordinate trajectories, positive amplitude $d$, and impulse count $c(t)\in\{0,1,2\}$. Under its stated dynamical assumptions, the pinned Foundation proves two exact equivalences:

$$
\left[\forall i\in\{0,1\},\quad 2|x_i(t+1)|\leq 3d\right]\quad\Longleftrightarrow\quad c(t)\leq 1
$$

$$
\left[\forall i\in\{0,1\},\quad 2|x_i(t+1)|\leq d\right]\quad\Longleftrightarrow\quad c(t)=0
$$

The model adapter links the two Boolean input memberships to this count. The required information changes with the numerical claim:

| Retained observation | Wide bound: $c\leq 1$ | Strict bound: $c=0$ |
|---|---|---|
| No simultaneous inputs | **PASS** | HOLD |
| No inputs at all | **PASS** | **PASS** |
| Simultaneous inputs | FAIL | FAIL |
| No observations | HOLD | HOLD |

This illustrates the direction of the construction: **derive the necessary observation distinction from the guarantee**, rather than assume that every ontology distinction is equally important.

The theorem `beacon_goal_exact` in [OntologyAssurance.lean](OntologyAssurance.lean) connects the Boolean question to the actual numerical claim using the upstream Beacon theorems. This is not a new numerical bound assumed as an ontology axiom.

## 2. Exact meaning, not just matching terminology

The specified fragment has finitely many named classes, one named observation individual, intersection, union, complement, and binary subclass/equivalence axioms. Membership is interpreted over an arbitrary nonempty domain; the domain need not itself be finite.

Let $T$ be a TBox and $K$ the retained class-expression assertions about the window. Exact enumeration of satisfying local assignments is proved in both directions:

- Every model of $T$ satisfying $K$ induces a satisfying local assignment at the named individual.
- Every locally satisfying assignment is realized in an interpretation of $T$ satisfying $K$ (by a explicit singleton-domain realization).

Missing evidence does not mean false. Explicit complement assertions constrain the assignment; absence of an assertion does not.

**Lean:** [OntologySemantics.lean](OntologySemantics.lean), `owl_model_projection_exact`, `owl_evidence_projection_exact`, `all_assignments`.

The checked input is a typed AST for this fragment. Actual restricted OWL Functional-Style Syntax examples are included in [data/](data/), with a rejecting parser and regression tests; parser-to-Lean equivalence has not been formally proved.

## 3. A necessary-and-sufficient characterization of goal-relative information

For a possible world, compile its required value $v$ and the set $A$ of identified evidence records it accepts into a profile $(v,A)$. A retained evidence set $K$ admits that profile exactly when $K\subseteq A$.

For each declared guarantee question $q$, preserve both possible outcomes:

$$
G_q(K)\iff\exists(v,A)\in P:\ q(v)=\mathrm{true}\ \land\ K\subseteq A,
$$

$$
B_q(K)\iff\exists(v,A)\in P:\ q(v)=\mathrm{false}\ \land\ K\subseteq A.
$$

| Good possible | Bad possible | Exact verdict |
|:---:|:---:|---|
| Yes | No | PASS |
| No | Yes | FAIL |
| Yes | Yes | HOLD |
| No | No | INCONSISTENT |

PASS and FAIL require a nonempty compatible-world set. An inconsistent set cannot establish a vacuous PASS. A numerical PASS is not permission to execute or finalize.

Let $\mathcal M_P(q,b)$ be the inclusion-maximal accepted-evidence masks in profile set $P$ with polarity $b=q(v)$. Then the main equivalence is:

$$
\begin{aligned}
&\forall q\in Q,\ \forall K,\ \mathrm{Verdict}_P(q,K)=\mathrm{Verdict}_R(q,K)\\
&\qquad\Longleftrightarrow\quad
\forall q\in Q,\ \forall b\in\{\mathrm{true},\mathrm{false}\},\quad
\mathcal M_P(q,b)=\mathcal M_R(q,b).
\end{aligned}
$$

Equality of maximal masks is understood modulo order and duplicates. The representation is sufficient because, within the finite profile collection, each mask is contained in a maximal mask of the same polarity. It is necessary because a missing essential maximal mask $A$ can be detected by retaining exactly $K=A$.

The result is strictly more flexible than exact reconstruction of all candidate values. Consider candidate sets $\{0,2\}$ and $\{0,1,2\}$ with a common accepted-evidence mask. They have different value sets but identical four-valued answers under **both** declared threshold questions and **every** retained-evidence context. When compatible, both have satisfying and violating witnesses; otherwise both are inconsistent.

This gives a canonical equivalence criterion relative to the assurance goals, not merely an equality test for today's verdict. The theorem also connects to the upstream `FutureEq` for arbitrary finite sequences of declared requests on a fixed candidate relation.

**Lean:** [GoalMinimal.lean](GoalMinimal.lean), `goal_maximal_iff`, `goal_summary_exact`, `omit_maximal_changes_answer`, `exact_report_iff`, `all_future_requests_iff`.

## 4. Assurance must be grounded in the admitted physical worlds

Even a logically satisfiable ontology can exclude a physically possible violating world and thereby report an incorrect PASS.

The bridge therefore makes four correspondence obligations explicit in `Grounding`:

| Obligation | Purpose |
|---|---|
| Coverage | Every admitted physical world has a related allowed finite assignment. |
| Realization | Every allowed finite assignment has a related admitted physical world. |
| Score correspondence | Related worlds and assignments agree on the physical impulse count at the window. |
| Evidence correspondence | Every catalogued observation agrees with its expression on related assignments. |

Together they establish exactness of the physical witness possibilities for every retention set within the declared catalogue, not just of the internal ontology. The ontology-to-Beacon theorem then proves the four physical verdicts, including nonvacuous PASS, from the actual numerical equivalences.

A concrete model proves all four obligations for **all admitted upstream one-step trajectories extended with the declared binary-input metadata**, not just the numerically sampled trajectories. The same fixture proves a counterexample: if the ontology incorrectly excludes concurrent inputs, its finite PASS can coexist with a physically violating world. A grounding that admits that world and preserves its trajectory is impossible.

**Lean:** [OntologyLifecycle.lean](OntologyLifecycle.lean), `compiled_physical_exact`, `four_physical_verdicts_exact`, `pass_physical_nonvacuous`; [OntologyFixture.lean](OntologyFixture.lean), `grounded`, `all_trajectories_covered`, `underapproximation_false_pass`, `impossible_grounding_for_false_pass`.

## 5. Evidence withdrawal and responsibility are part of the guarantee

For a fixed grounded ontology and question, withdrawing evidence enlarges the set of compatible worlds. Both kinds of existing witnesses are preserved:

| Previous verdict | Possible verdicts after withdrawal |
|---|---|
| PASS | PASS or HOLD |
| FAIL | FAIL or HOLD |
| HOLD | HOLD |
| INCONSISTENT | Not constrained by the previous absence of witnesses |

TBox changes, changed goals, and new evidence are separate operations requiring re-checking. Even when a changed ontology gives the same verdict, a packet or credential bound to the old typed context cannot be accepted as current.

The checked concrete lifecycle is:

| Generation | Conditions | Exact result | Responsibility |
|:---:|---|---|---|
| 1 | Two supporting evidence records | PASS | No previous open duty |
| 2 | Both withdrawn | HOLD | A new duty is enrolled |
| 3 | A supporting record is restored; ontology changes | PASS | Transferred duty remains open; finalization blocked |
| 4 | Fresh check, authorized closure and current independent gates | PASS | Finalization possible |

The upstream responsibility logic is used directly. Every old duty, and each new duty arising from a non-PASS, has a sound endpoint along the authorized history. A restored PASS cannot discharge an open duty; terminal finalization additionally requires no unresolved duties and all seven current, trusted and asserted credential classes: attribution, authority, approval, authenticity, execution, effect and resource.

**Lean:** [OntologyLifecycle.lean](OntologyLifecycle.lean), `withdrawal_verdicts`, `stale_packet_rejected`, `typed_gate_sound`, `ontology_end_to_end`, `run_end_to_end`, `no_close_no_disappearance`; [OntologyFixture.lean](OntologyFixture.lean), `fixture_run_sound`, `restored_pass_still_open`, `authorized_closing_trace`, `finalization_after_authorized_closure`, `stale_gates_not_ready`.

## 6. Verification record

### Machine-checked results

| Source | Declared axiom audits |
|---|---:|
| [OntologyAssurance.lean](OntologyAssurance.lean) — core bridge | 12 |
| [OntologySemantics.lean](OntologySemantics.lean) — semantic correspondence | 9 |
| [GoalMinimal.lean](GoalMinimal.lean) — goal-relative exactness | 17 |
| [OntologyLifecycle.lean](OntologyLifecycle.lean) — grounding and lifecycle | 19 |
| [OntologyFixture.lean](OntologyFixture.lean) — concrete realization and counterexamples | 17 |
| **This repository** | **74** |
| Pinned upstream source modules | 33 |
| **Total** | **107** |

All five repository modules and ten exact upstream source modules were compiled from scratch with Lean 4.19.0, warnings treated as errors, and no cached compiled artifacts. The declared audits allow only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx` or unexpected axiom was reported. The [machine-readable verification record](LEAN_VERIFICATION.json) records the source SHA-256 fingerprints, exact upstream Git blob hashes, and per-declaration dependencies for this repository.

**Independently reproduced on GitHub Actions.** On December 18, 2026, [workflow run #4](https://github.com/GhostDriftTheory/beacon-ontology-assurance/actions/runs/50201213202) passed the Python byte-for-byte regression check, the Lean 4.19.0 Lake build, and the isolated source and axiom audit (74 repository and 33 upstream reports). The bundled `LEAN_VERIFICATION.json` remains the original local verification snapshot (`remote_ci: NOT_RUN`); the linked successful run provides the remote verification evidence.

### Independent executable diagnostics

The Python reference evaluator tests the three included synthetic ontologies over all 256 evidence-retention subsets per ontology. These are diagnostics, not performance benchmarks.

| Diagnostic | Observed result |
|---|---:|
| Full ontology vs finite candidate sets | 768 / 768 equal |
| Full ontology vs four-valued projection | 1,536 / 1,536 equal |
| One-step arithmetic vs verdicts, three amplitudes | 4,608 / 4,608 equal |
| Goal-maximal summary vs original verdicts | 1,536 / 1,536 equal |
| Goal-maximal equality iff all declared answers agree (tiny relation pairs) | 4,096 / 4,096 |
| Essential maximal polarity masks (tiny relations) | 216 / 216 |
| Candidate-relative equivalence (tiny relation pairs) | 65,536 / 65,536 |
| Equivalent-schema A vs B, declared context/rule answers | 512 / 512 equal |
| Semantically drifted B vs A | 42 / 512 answers changed |

The A/B pair varies vocabulary and irrelevant classes while preserving the declared semantics. In B_drift, a conjunction is replaced with a disjunction: the same observation label acquires a different meaning. Equal answers for one goal can conceal a change for another. All diagnostic results are in [RESULT.json](RESULT.json).

## Reproduce

**Python 3.10+** (standard library only):

```bash
python3 verify.py > reproduced.json
diff -u RESULT.json reproduced.json
```

**Lean 4.19.0**, Git access to the pinned foundations, and the committed `lake-manifest.json`:

```bash
lake build --wfail
```

For the exact audit used for the verification record, obtain the pinned upstream sources below. The source-root layout combines `BeaconFiniteClosure.lean` and `ResponsibilityOS/*.lean`; the manifest specifies the ten required files and Git blob hashes.

```bash
git clone --no-checkout https://github.com/GhostDriftTheory/beacon-finite-closure-foundations.git /tmp/ontology-beacon
git -C /tmp/ontology-beacon checkout --detach 61a87eba4c0c059c944474bbfd4c0d06c44b4a0f
git clone --no-checkout https://github.com/GhostDriftTheory/responsibility-os-foundations.git /tmp/ontology-responsibility
git -C /tmp/ontology-responsibility checkout --detach 911660d57f20ae9a38605120375b8ca58713a096
mkdir -p /tmp/ontology-upstream
cp /tmp/ontology-beacon/BeaconFiniteClosure.lean /tmp/ontology-upstream/
cp -r /tmp/ontology-responsibility/ResponsibilityOS /tmp/ontology-upstream/
python3 verify_lean_local.py --upstream-root /tmp/ontology-upstream --output /tmp/ontology-audit --lean "$(elan which lean)"
```

The audit command resolves the pinned Lean executable through Elan before entering the isolated directory; for a standalone Lean installation, supply its absolute executable path via `--lean`. The last command checks every required blob against [UPSTREAM_FILES.json](UPSTREAM_FILES.json), compiles the 15 modules in an isolated temporary directory, and regenerates the audit transcript and machine-readable result. No compiled upstream artifacts are required. The bundled [GitHub Actions workflow](.github/workflows/verify.yml) runs Python diagnostics, the Lake build, and the exact isolated audit against Git-blob-checked sources from the pinned Lake dependencies. The latest CI status is shown by the badge above.

## Foundation repositories

The actual pinned upstream dependencies are:

- [Beacon × Finite Closure — Foundations](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations/tree/61a87eba4c0c059c944474bbfd4c0d06c44b4a0f): quantitative exactness, finite closure, four-valued semantics, and lifecycle.
- [Responsibility OS — Mathematical Foundations](https://github.com/GhostDriftTheory/responsibility-os-foundations/tree/911660d57f20ae9a38605120375b8ca58713a096): model-specific observation bounds and obligation lineage.

[Gray-Zone Assurance](https://github.com/GhostDriftTheory/beacon-gray-zone-assurance) is a related application direction, not an additional theorem or performance result of this repository.

## Relationship to prior research and scope

Description logic, query-relative ontology preservation, axiom pinpointing, assumption-based truth maintenance, provenance, ontology-based assurance cases and partial-observation monitoring all have established research traditions. See [REFERENCES.md](REFERENCES.md) for primary standards, prior work and the comparison boundary.

The contribution here is the specific machine-checked composition of these guarantees with the **actual Beacon-derived numerical observation conditions and Responsibility OS lineage**, including the necessary-and-sufficient goal-relative information criterion, not a claim to have invented ontology reduction, finite monitoring or obligation tracking individually. A composed DL/SAT reasoner, monitor and duty registry may achieve the same semantics; comparative performance and general framework superiority are not established here.

The limits of the proof are explicit:

- The typed single-individual Boolean class-expression fragment excludes roles, quantifiers, cardinalities, datatypes, imports and multi-individual interaction; text-parser equivalence is unproved.
- Goal-relative minimality concerns the preserved answer equivalence and inclusion-maximal masks, not the fewest bits, acquisition cost or runtime. A new goal, catalogue or semantic context requires a fresh preservation argument or recomputation.
- Physical coverage, realization, observation and score correspondence must be established for a target domain. Authentication, calibration and the validity of actual external credentials are not derived from an ontology.
- Arbitrary finite checked histories assume authorized steps, fixed typed dimensions and a fixed origin; they do not establish real-world progress or discharge of legal responsibility. Concurrent origins and changes in type dimensions are outside the run theorem.
- Python diagnostics are a separate implementation, not a formal equivalence proof of Python against Lean. No operational or economic superiority is claimed.

## 日本語

本研究は、企業ごとに異なるオントロジーを、Beacon × 有限閉包と責任OSの共通数理へ接続するものです。**保証したい結論から、どの意味・観測の区別を保存する必要があるかを逆算する**ことを中心に、限定OWLの意味論の双方向保存、保証目的に相対的な必要十分条件、物理的保証と証拠撤回・責任承継の統合をLeanで形式検証しました。

意味が同じ範囲では保証に必要な区別の保持を判定でき、同じ用語でも意味が変われば旧文脈の証明や権限証拠を無条件に再利用できません。現実との対応条件も明示し、その失敗による誤ったPASSの反例まで証明しています。金融、製造、物流等への展開では、各領域の物理的・意味的対応条件を別途立証する必要があります。

---

## Rights and licensing

Copyright © 2026 AI Assurance, Inc. All rights reserved.

No copyright or patent license is granted beyond rights required by applicable law or GitHub's Terms of Service. The upstream repositories retain their respective rights statements and terms. See [NOTICE](NOTICE).
