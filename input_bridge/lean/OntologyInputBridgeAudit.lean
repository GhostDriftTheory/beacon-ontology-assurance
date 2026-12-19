import Lean
import OntologyInputBridgeIntegration
import OntologyInputBridgeRuntime

open Lean Elab Command

/-! Audit imported constants by declaring module, including private helpers and
generated constants, not just the hand-written #print axioms commands.
Audit tool runs in elaborator; it is not an additional mathematical axiom. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let targets := [`OntologyInputBridge, `OntologyInputBridgeRegression,
    `OntologyInputBridgeIntegration, `OntologyInputBridgeRuntime]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut counts : Array (Name × Nat) := targets.toArray.map (fun m => (m,0))
  let mut unsafeCounts : Array (Name × Nat) := targets.toArray.map (fun m => (m,0))
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx]!
    if !targets.contains m then continue
    -- Lean emits unsafe compiler-stage auxiliary constants for executable
    -- definitions. They cannot be used in safe theorem proofs. Count them
    -- separately rather than misrepresent them as kernel axioms.
    if ci.isUnsafe then
      unsafeCounts := unsafeCounts.map (fun (moduleName,c) => (moduleName, if moduleName == m then c+1 else c))
      continue
    let ax ← Lean.collectAxioms name
    for a in ax do
      if !allowed.contains a then throwError "Unexpected axiom {a} in {name}"
    counts := counts.map (fun (moduleName,c) => (moduleName, if moduleName == m then c+1 else c))
  for (m,c) in counts do
    if c == 0 then throwError "No constants found in {m}"
    logInfo m!"AUDITED_SAFE_CONSTANTS {m}: {c}"
  for (m,c) in unsafeCounts do
    logInfo m!"EXCLUDED_UNSAFE_CONSTANTS {m}: {c}"
  logInfo m!"ALL_NEW_SAFE_CONSTANTS_STANDARD_AXIOMS_ONLY"
