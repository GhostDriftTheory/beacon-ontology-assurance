import OntologyInputBridgeRegression
import OntologyLifecycle

/-! Integration-level closed regression: use the actual existing goal-relative
verdict evaluator, not a newly invented truth table. The source-to-physical
grounding contract is deliberately not assumed for these synthetic inputs. -/
namespace OntologyAssurance.OWL.InputBridge.Integration
open OntologyAssurance.LifecycleBridge
open OntologyAssurance.OWL.InputBridge.Regression
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def driftStmts : List (Statement 3) :=
  [.classDecl 0, .classDecl 1, .classDecl 2, .windowDecl,
   .equiv (.atom 2) (.or2 (.atom 0) (.atom 1))]

def strictContext (T : List (Axiom 3)) : Context 1 3 :=
  ⟨⟨"origin","window","action","owner","model","calibration","strict",1⟩,
   0,.strict,T,0,1,[.neg (.atom 2)],[0]⟩

theorem checked_base_tbox :
    checkedTBox sourceBase namesBase stmtsBase gapsBase = some expectedBase := by decide

theorem unchecked_drift_changes_verdict :
    (strictContext (compileTBox stmtsBase)).verdictAt [0] = .hold ∧
    (strictContext (compileTBox driftStmts)).verdictAt [0] = .pass := by decide

theorem drift_tbox_rejected_at_input :
    checkedTBox sourceBase namesBase driftStmts gapsBase = none := by decide

theorem omitted_axiom_rejected_at_input :
    checkedTBox sourceBase namesBase (stmtsBase.take 4) gapsBase = none := by decide

/-- This is an explicit local gate for the existing typed verifier. No
production transport, name-to-role mapping or authentication is assumed. -/
def verifyWithSource {h n : Nat} (source : String) (names : List String)
    (ss : List (Statement n)) (gs : List String) (s : Context h n)
    (p : Packet h n) : Bool :=
  (checkedTBox source names ss gs == some s.tbox) && verify s p

theorem verifyWithSource_sound {h n : Nat} (source : String) (names : List String)
    (ss : List (Statement n)) (gs : List String) (s : Context h n) (p : Packet h n)
    (ok : verifyWithSource source names ss gs s p = true) :
    (docOK names ss = true ∧ ExactLayout source (docTokens names ss) gs) ∧
      s.tbox = compileTBox ss ∧ verify s p = true := by
  have hcheck : checkedTBox source names ss gs = some s.tbox ∧ verify s p = true := by
    simpa [verifyWithSource] using ok
  obtain ⟨hs, ht⟩ := checkedTBox_sound source names ss gs s.tbox hcheck.1
  exact ⟨hs, ht, hcheck.2⟩

theorem replays_with_drift_rejected :
    verifyWithSource sourceBase namesBase stmtsBase gapsBase
      (strictContext (compileTBox driftStmts))
      ⟨strictContext (compileTBox driftStmts), .pass⟩ = false := by decide

theorem correct_hold_packet_accepted :
    verifyWithSource sourceBase namesBase stmtsBase gapsBase
      (strictContext (compileTBox stmtsBase))
      ⟨strictContext (compileTBox stmtsBase), .hold⟩ = true := by decide

#print axioms checked_base_tbox
#print axioms unchecked_drift_changes_verdict
#print axioms drift_tbox_rejected_at_input
#print axioms omitted_axiom_rejected_at_input
#print axioms verifyWithSource_sound
#print axioms replays_with_drift_rejected
#print axioms correct_hold_packet_accepted

end OntologyAssurance.OWL.InputBridge.Integration
