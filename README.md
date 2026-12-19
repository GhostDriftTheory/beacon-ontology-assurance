# Beacon × Finite Closure — Ontology Assurance

[![Verify ontology bridge](https://github.com/GhostDriftTheory/beacon-ontology-assurance/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/GhostDriftTheory/beacon-ontology-assurance/actions/workflows/verify.yml)

**From enterprise OWL source to independently checkable, goal-relative assurance and responsibility.**

**Check the meaning that enters the mathematics. Derive the information the guarantee requires. Preserve responsibility when evidence changes.**

Research by **AI Assurance, Inc.** · v0.3.0 · December 19, 2026

**Lean 4.19.0 — 20 modules compiled from source; 140 declared axiom-dependency audits passed (107 in this repository, 33 upstream).** [Local verification record](input_bridge/LEAN_VERIFICATION.json) · [Reproduce](#reproduce)

The input-bridge extension adds 8 general theorems and 25 closed kernel regressions, with actual Lean runtime checks on 260 admitted documents, 44 rejected inputs and 4,331 assignment truth vectors. The original v0.2.0 remote CI record is retained below; see [GitHub Actions](https://github.com/GhostDriftTheory/beacon-ontology-assurance/actions/workflows/verify.yml) for separate, commit-specific remote verification evidence.

An ontology defines what an enterprise's concepts, observations and rules mean. It does not, by itself, establish which distinctions are necessary to guarantee a numerical outcome, whether that guarantee survives withdrawal of evidence, or whether an unresolved responsibility has been discharged.

This repository connects **ontology semantics**, **Beacon × Finite Closure** and the **Responsibility OS** through a machine-checked mathematical bridge. Rather than preserving every fact indiscriminately, it starts from the guarantee to be established and characterizes exactly which evidence distinctions must be preserved for the declared questions.

The new independent input boundary connects restricted OWL Functional Syntax text to the typed model used by the existing proofs. It checks a proposed syntax witness against the original text, rejects mismatches, and passes only the checked TBox to the typed assurance gate. The existing parser is not replaced or assumed correct. This gives an independent verifier a concrete way to check that the typed claim refers to the checked rule text, rather than trusting the parser that produced it.

## Four formally verified contributions

| Contribution | What is proved |
|---|---|
| **Independent input assurance** | For an accepted source witness in the specified syntax fragment, the reconstructed original text and compiled typed TBox agree under the stated reconstruction relation. The source-aware gate requires that exact TBox and the existing typed verifier to accept. |
| **Exact semantic reduction** | For a typed OWL 2 class-expression fragment, finite assignments capture precisely the possible memberships of the named observation individual in arbitrary-domain models, including retained evidence. |
| **Goal-relative minimality** | All four-valued answers, for every declared question and every evidence-retention context, agree **if and only if** the corresponding maximal evidence masks agree, separately for satisfying and violating possibilities. Omitting an essential maximal mask changes an answer in some context. |
| **Assurance and responsibility continuity** | Under explicit physical grounding, the reduced representation yields exact numerical verdicts using actual Beacon theorems. Checking, withdrawal, version-bound credentials, and authorized responsibility transitions compose over arbitrary finite checked runs. |

These are precise results for the stated fragment and mathematical contracts, not claims about all of OWL, all physical systems, or minimum storage or acquisition cost.

## Architecture

```mermaid
flowchart TD
    O["Restricted OWL source text"] --> I["Independent Lean source / witness check"]
    D["Proposed AST from existing parser"] --> I
    I -->|Checked typed TBox| A["Exact finite local assignments"]
    I -->|Mismatch| X["Reject input"]
    K["Typed evidence catalogue and retained records"] --> A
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
    C --> I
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
- Every locally satisfying assignment is realized in an interpretation of $T$ satisfying $K$ (by an explicit singleton-domain realization).

Missing evidence does not mean false. Explicit complement assertions constrain the assignment; absence of an assertion does not.

**Lean:** [OntologySemantics.lean](OntologySemantics.lean), `owl_model_projection_exact`, `owl_evidence_projection_exact`, `all_assignments`.

### 2.1 Independent checking at the source boundary

A formally correct downstream verdict can still be wrong relative to the original enterprise rules if a parser or adapter changes their meaning. The restriction of the source language makes independent checking practical: validate class declarations and indices, reconstruct the exact source text from the proposed syntax witness and whitespace gaps, and compile that accepted witness to the existing typed TBox.

The checker reuses the original `owl_evidence_projection_exact` theorem; it does not introduce an alternative ontology semantics. The source-aware verification gate additionally checks equality with the TBox used by the existing typed context.

**A concrete counterexample, not just a parser-quality test.** Let class C mean A AND B, retain the assertion NOT C, and require zero active inputs. Under the original ontology, both zero and one active input remain possible. Changing AND to OR in the proposed AST incorrectly eliminates the one-input alternatives.

| Same source and retained observation | Possible active-input counts | Strict guarantee: zero inputs |
|---|---|---|
| C = A AND B (original meaning) | 0 or 1 | HOLD |
| C = A OR B (altered AST) | 0 | Incorrect PASS |
| Independent source-aware verification | Altered witness or TBox rejected | No acceptance of that PASS |

The difference is evaluated by the original `Context.verdictAt`; the proof checks rejection at both the input boundary and the source-aware packet gate. A genuinely changed source is a new context, not an automatically invalid ontology.

**Lean:** [Input checker](input_bridge/lean/OntologyInputBridge.lean), `accepted_source`, `checkedTBox_sound`, `accepted_surface_projection`; [integration](input_bridge/lean/OntologyInputBridgeIntegration.lean), `verifyWithSource_sound`, `unchecked_drift_changes_verdict`, `drift_tbox_rejected_at_input`, `replays_with_drift_rejected`.

This is a certificate-checking architecture: the supplied witness must pass the checker for the original text. It is not a proof of the Python parser's behavior on every input, all OWL syntax, semantic equivalence of arbitrary rewrites, or authenticity of the source. Name-to-role mappings, retained evidence, grounding and independent credentials remain explicit conditions. [Input bridge scope and reproduction](input_bridge/README.md).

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
| Existing five modules (unchanged) | 74 |
| [Input bridge](input_bridge/lean/OntologyInputBridge.lean) — general theorems | 7 |
| [Fixed regression](input_bridge/lean/OntologyInputBridgeRegression.lean) — closed kernel checks | 19 |
| [Source-aware integration](input_bridge/lean/OntologyInputBridgeIntegration.lean) — one general theorem and six closed checks | 7 |
| **This repository** | **107** |
| Pinned upstream source modules | 33 |
| **Total** | **140** |

The isolated local audit compiles ten repository modules (five existing, five new including the runtime and audit helper) and ten pinned upstream source modules from scratch, with warnings treated as errors and no cached project compiled artifacts. The 140 declared audits allow only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx` or unexpected axiom was reported. The additional audit enumerates 276 safe constants in the four new target modules, including auxiliary definitions. The 914 unsafe compiler-stage constants are separately counted and excluded; the safe-constant audit is not 276 new general theorems.

**Original remote verification preserved.** On December 18, 2026, [workflow run #4](https://github.com/GhostDriftTheory/beacon-ontology-assurance/actions/runs/50201213202) passed the Python byte-for-byte regression check, Lean build and 107 declared audits for v0.2.0. Its [local verification snapshot](LEAN_VERIFICATION.json) remains unchanged. The extension's [local verification snapshot](input_bridge/LEAN_VERIFICATION.json) is a separate record for the 20-module build and 140 declared audits; it does not claim a new successful remote CI run.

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

#### Independent input bridge runtime diagnostics

| Diagnostic (Lean runtime, not kernel theorem counts) | Observed result |
|---|---:|
| Published, boundary and generated documents accepted | 260 / 260 |
| Altered source, malformed witness or out-of-range indices rejected | 44 / 44 |
| Per-assignment axiom truth vectors equal to the direct n-ary reference evaluator | 4,331 / 4,331 |

The 19 input-checker and 6 integration closed kernel regressions use `by decide`. The larger finite diagnostic separately reads the OWL source document and proposed witness manifest, invokes the Lean checker and compares its compiled TBox evaluation with the independent reference oracle. All 304 documents and their manifest are generated in a temporary directory; no generated corpus or compiled artifacts are committed.

## Reproduce

**Python 3.10+** (standard library only):

```bash
python3 verify.py > reproduced.json
diff -u RESULT.json reproduced.json
python3 -u input_bridge/tests/test_bridge.py
python3 input_bridge/make_lean_fixtures.py --check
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
python3 verify_lean_local.py --upstream-root /tmp/ontology-upstream --output /tmp/ontology-audit --lean "$(elan which lean)" --input-bridge
```

The audit command resolves the pinned Lean executable through Elan before entering the isolated directory; for a standalone Lean installation, supply its absolute executable path via `--lean`. The last command checks every required blob against [UPSTREAM_FILES.json](UPSTREAM_FILES.json), compiles all 20 modules in an isolated temporary directory, regenerates the deterministic input corpus, runs the Lean runtime diagnostics, and writes the audit transcript and machine-readable result. No compiled upstream artifacts are required. The bundled [GitHub Actions workflow](.github/workflows/verify.yml) is configured to run the unchanged baseline Python diagnostics, new input regressions, the Lake build, and the extended exact isolated audit against Git-blob-checked pinned sources. Omit `--input-bridge` to reproduce the original 15-module audit. Successful workflow runs retain the isolated audit output as a 14-day Actions artifact. The badge reflects the workflow status for the branch, not a separate proof of scope or coverage.

## Foundation repositories

The actual pinned upstream dependencies are:

- [Beacon × Finite Closure — Foundations](https://github.com/GhostDriftTheory/beacon-finite-closure-foundations/tree/61a87eba4c0c059c944474bbfd4c0d06c44b4a0f): quantitative exactness, finite closure, four-valued semantics, and lifecycle.
- [Responsibility OS — Mathematical Foundations](https://github.com/GhostDriftTheory/responsibility-os-foundations/tree/911660d57f20ae9a38605120375b8ca58713a096): model-specific observation bounds and obligation lineage.

[Gray-Zone Assurance](https://github.com/GhostDriftTheory/beacon-gray-zone-assurance) is a related application direction, not an additional theorem or performance result of this repository.

## Relationship to prior research and scope

Description logic, query-relative ontology preservation, axiom pinpointing, assumption-based truth maintenance, provenance, ontology-based assurance cases and partial-observation monitoring all have established research traditions. See [REFERENCES.md](REFERENCES.md) for primary standards, prior work and the comparison boundary.

The contribution here is the specific machine-checked composition of these guarantees with the **actual Beacon-derived numerical observation conditions and Responsibility OS lineage**, including independent source checking and the necessary-and-sufficient goal-relative information criterion, not a claim to have invented ontology reduction, finite monitoring or obligation tracking individually. A composed DL/SAT reasoner, monitor and duty registry may achieve the same semantics; comparative performance and general framework superiority are not established here.

The limits of the proof are explicit:

- The typed single-individual Boolean class-expression fragment excludes roles, quantifiers, cardinalities, datatypes, imports and multi-individual interaction; the independent checker covers its declared fixed-prefix, ASCII-whitespace source/witness reconstruction relation. Whole-parser equivalence, arbitrary OWL lexical grammar equivalence and complete acceptance are unproved.
- Goal-relative minimality concerns the preserved answer equivalence and inclusion-maximal masks, not the fewest bits, acquisition cost or runtime. A new goal, catalogue or semantic context requires a fresh preservation argument or recomputation.
- The JSON/file transport is an executable diagnostic adapter, not a formally verified production input channel. A checked TBox is not sufficient to authenticate original sources, bind all name-to-role mappings and evidence, or authorize action.
- Physical coverage, realization, observation and score correspondence must be established for a target domain. Authentication, calibration and the validity of actual external credentials are not derived from an ontology.
- Arbitrary finite checked histories assume authorized steps, fixed typed dimensions and a fixed origin; they do not establish real-world progress or discharge of legal responsibility. Concurrent origins and changes in type dimensions are outside the run theorem.
- Python diagnostics are a separate implementation, not a formal equivalence proof of Python against Lean. No operational or economic superiority is claimed.

## 日本語

本研究は、企業ごとに異なるオントロジーを、Beacon × 有限閉包と責任OSの共通数理へ接続するものです。**保証したい結論から、どの意味・観測の区別を保存する必要があるかを逆算する**ことを中心に、限定OWLの意味論の双方向保存、保証目的に相対的な必要十分条件、物理的保証と証拠撤回・責任承継の統合をLeanで形式検証しました。

今回の更新では、限定OWLの原文と構文証人をLeanで独立照合し、検査済みのTBoxを既存の保証判定に接続しました。ANDがORへ置き換わるとHOLDが誤PASSになり得ることを既存判定器で再現し、その原文不一致・異なるTBoxに結び付いたPASSパケットを拒否することも形式検証しています。**数学的に正しい保証を、誤った意味に対して発行してしまう問題に、入力段階から取り組みます。**

意味が同じ範囲では保証に必要な区別の保持を判定でき、同じ用語でも意味が変われば旧文脈の証明や権限証拠を無条件に再利用できません。現実との対応条件も明示し、その失敗による誤ったPASSの反例まで証明しています。金融、製造、物流等への展開では、各領域の物理的・意味的対応条件を別途立証する必要があります。

---

## Rights and licensing

Copyright © 2026 AI Assurance, Inc. All rights reserved.

**Patent notice (patent applications pending):** Certain technologies relevant to this research are the subject of pending international patent applications **PCT/JP2026/036342** and **PCT/JP2026/037534**. This notice does not assert that a patent has been granted or that every part of this repository falls within a patent claim.

No copyright or patent license, express or implied, is granted by this publication beyond rights provided by applicable law or GitHub's Terms of Service. Uses requiring permission beyond those rights, including commercial implementation or incorporation into products or services where a license is required, require separate prior written authorization from the applicable rights holder.

The upstream repositories retain their respective rights statements and terms. See [NOTICE](NOTICE).
