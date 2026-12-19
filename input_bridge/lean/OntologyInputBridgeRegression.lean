import OntologyInputBridge

namespace OntologyAssurance.OWL.InputBridge.Regression
open OntologyAssurance.OWL.InputBridge
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def sourceA : String := "Prefix(:=<urn:beacon-ontology-assurance#>)\nOntology(\n  Declaration(Class(:SourceA))\n  Declaration(Class(:SourceB))\n  Declaration(Class(:Concurrent))\n  Declaration(Class(:Idle))\n  Declaration(Class(:Tag))\n  Declaration(Class(:Decor1))\n  Declaration(Class(:Decor2))\n  Declaration(Class(:Decor3))\n  Declaration(NamedIndividual(:window))\n  EquivalentClasses(:Concurrent ObjectIntersectionOf(:SourceA :SourceB))\n  EquivalentClasses(:Idle ObjectComplementOf(ObjectUnionOf(:SourceA :SourceB)))\n)\n"
def namesA : List String := ["SourceA", "SourceB", "Concurrent", "Idle", "Tag", "Decor1", "Decor2", "Decor3"]
def stmtsA : List (Statement 8) := [(.classDecl 0), (.classDecl 1), (.classDecl 2), (.classDecl 3), (.classDecl 4), (.classDecl 5), (.classDecl 6), (.classDecl 7), (.windowDecl), (.equiv (.atom 2) (.and2 (.atom 0) (.atom 1))), (.equiv (.atom 3) (.neg (.or2 (.atom 0) (.atom 1))))]
def gapsA : List String := ["", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", " ", "", "", " ", "", "", "\n  ", "", "", " ", "", "", "", "", " ", "", "", "", "\n", "\n"]
def expectedA : List (Axiom 8) := [(.equiv (.atom 2) (.inter (.atom 0) (.atom 1))), (.equiv (.atom 3) (.neg (.union (.atom 0) (.atom 1))))]
theorem acceptA : check sourceA namesA stmtsA gapsA = true := by decide
theorem compileA : compileTBox stmtsA = expectedA := by decide
#print axioms acceptA
#print axioms compileA

def sourceB : String := "Prefix(:=<urn:beacon-ontology-assurance#>)\nOntology(\n  Declaration(Class(:Alpha))\n  Declaration(Class(:Beta))\n  Declaration(Class(:Overlap))\n  Declaration(Class(:Quiet))\n  Declaration(Class(:Badge))\n  Declaration(Class(:AlphaAlias))\n  Declaration(Class(:Department))\n  Declaration(Class(:Color))\n  Declaration(Class(:Batch))\n  Declaration(Class(:Region))\n  Declaration(NamedIndividual(:window))\n  EquivalentClasses(:AlphaAlias :Alpha)\n  EquivalentClasses(:Overlap ObjectIntersectionOf(:AlphaAlias :Beta))\n  EquivalentClasses(:Quiet ObjectComplementOf(ObjectUnionOf(:AlphaAlias :Beta)))\n)\n"
def namesB : List String := ["Alpha", "Beta", "Overlap", "Quiet", "Badge", "AlphaAlias", "Department", "Color", "Batch", "Region"]
def stmtsB : List (Statement 10) := [(.classDecl 0), (.classDecl 1), (.classDecl 2), (.classDecl 3), (.classDecl 4), (.classDecl 5), (.classDecl 6), (.classDecl 7), (.classDecl 8), (.classDecl 9), (.windowDecl), (.equiv (.atom 5) (.atom 0)), (.equiv (.atom 2) (.and2 (.atom 5) (.atom 1))), (.equiv (.atom 3) (.neg (.or2 (.atom 5) (.atom 1))))]
def gapsB : List String := ["", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", " ", "", "\n  ", "", "", " ", "", "", " ", "", "", "\n  ", "", "", " ", "", "", "", "", " ", "", "", "", "\n", "\n"]
def expectedB : List (Axiom 10) := [(.equiv (.atom 5) (.atom 0)), (.equiv (.atom 2) (.inter (.atom 5) (.atom 1))), (.equiv (.atom 3) (.neg (.union (.atom 5) (.atom 1))))]
theorem acceptB : check sourceB namesB stmtsB gapsB = true := by decide
theorem compileB : compileTBox stmtsB = expectedB := by decide
#print axioms acceptB
#print axioms compileB

def sourceB_drift : String := "Prefix(:=<urn:beacon-ontology-assurance#>)\nOntology(\n  Declaration(Class(:Alpha))\n  Declaration(Class(:Beta))\n  Declaration(Class(:Overlap))\n  Declaration(Class(:Quiet))\n  Declaration(Class(:Badge))\n  Declaration(Class(:AlphaAlias))\n  Declaration(Class(:Department))\n  Declaration(Class(:Color))\n  Declaration(Class(:Batch))\n  Declaration(Class(:Region))\n  Declaration(NamedIndividual(:window))\n  EquivalentClasses(:AlphaAlias :Alpha)\n  EquivalentClasses(:Overlap ObjectUnionOf(:AlphaAlias :Beta))\n  EquivalentClasses(:Quiet ObjectComplementOf(ObjectUnionOf(:AlphaAlias :Beta)))\n)\n"
def namesB_drift : List String := ["Alpha", "Beta", "Overlap", "Quiet", "Badge", "AlphaAlias", "Department", "Color", "Batch", "Region"]
def stmtsB_drift : List (Statement 10) := [(.classDecl 0), (.classDecl 1), (.classDecl 2), (.classDecl 3), (.classDecl 4), (.classDecl 5), (.classDecl 6), (.classDecl 7), (.classDecl 8), (.classDecl 9), (.windowDecl), (.equiv (.atom 5) (.atom 0)), (.equiv (.atom 2) (.or2 (.atom 5) (.atom 1))), (.equiv (.atom 3) (.neg (.or2 (.atom 5) (.atom 1))))]
def gapsB_drift : List String := ["", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", "", "", "", "", "\n  ", "", "", " ", "", "\n  ", "", "", " ", "", "", " ", "", "", "\n  ", "", "", " ", "", "", "", "", " ", "", "", "", "\n", "\n"]
def expectedB_drift : List (Axiom 10) := [(.equiv (.atom 5) (.atom 0)), (.equiv (.atom 2) (.union (.atom 5) (.atom 1))), (.equiv (.atom 3) (.neg (.union (.atom 5) (.atom 1))))]
theorem acceptB_drift : check sourceB_drift namesB_drift stmtsB_drift gapsB_drift = true := by decide
theorem compileB_drift : compileTBox stmtsB_drift = expectedB_drift := by decide
#print axioms acceptB_drift
#print axioms compileB_drift

def sourceNary : String := "Prefix(:=<urn:beacon-ontology-assurance#>)\nOntology(Declaration(Class(:A))SubClassOf(ObjectIntersectionOf(:A :B ObjectUnionOf(:A :C :B)) ObjectComplementOf(:C))Declaration(NamedIndividual(:window))Declaration(Class(:B))Declaration(Class(:C))EquivalentClasses(:C ObjectUnionOf(:A :B :C :A)))"
def namesNary : List String := ["A", "B", "C"]
def stmtsNary : List (Statement 3) := [(.classDecl 0), (.sub (.andMore (.atom 0) (.and2 (.atom 1) (.orMore (.atom 0) (.or2 (.atom 2) (.atom 1))))) (.neg (.atom 2))), (.windowDecl), (.classDecl 1), (.classDecl 2), (.equiv (.atom 2) (.orMore (.atom 0) (.orMore (.atom 1) (.or2 (.atom 2) (.atom 0)))))]
def gapsNary : List String := ["", "", "", "", "", "", "", "", "", "", "", "", "", "", " ", " ", "", "", " ", " ", "", "", " ", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", " ", "", "", " ", " ", " ", "", "", "", ""]
def expectedNary : List (Axiom 3) := [(.sub (.inter (.atom 0) (.inter (.atom 1) (.union (.atom 0) (.union (.atom 2) (.atom 1))))) (.neg (.atom 2))), (.equiv (.atom 2) (.union (.atom 0) (.union (.atom 1) (.union (.atom 2) (.atom 0)))))]
theorem acceptNary : check sourceNary namesNary stmtsNary gapsNary = true := by decide
theorem compileNary : compileTBox stmtsNary = expectedNary := by decide
#print axioms acceptNary
#print axioms compileNary

def sourceBase : String := "Prefix(:=<urn:beacon-ontology-assurance#>)\nOntology(Declaration(Class(:A))Declaration(Class(:B))Declaration(Class(:C))Declaration(NamedIndividual(:window))EquivalentClasses(:C ObjectIntersectionOf(:A :B)))"
def namesBase : List String := ["A", "B", "C"]
def stmtsBase : List (Statement 3) := [(.classDecl 0), (.classDecl 1), (.classDecl 2), (.windowDecl), (.equiv (.atom 2) (.and2 (.atom 0) (.atom 1)))]
def gapsBase : List String := ["", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", " ", "", "", " ", "", "", "", ""]
def expectedBase : List (Axiom 3) := [(.equiv (.atom 2) (.inter (.atom 0) (.atom 1)))]
theorem acceptBase : check sourceBase namesBase stmtsBase gapsBase = true := by decide
theorem compileBase : compileTBox stmtsBase = expectedBase := by decide
#print axioms acceptBase
#print axioms compileBase

def sourceEmpty : String := "Prefix(:=<urn:beacon-ontology-assurance#>)\nOntology(Declaration(NamedIndividual(:window)))"
def namesEmpty : List String := []
def stmtsEmpty : List (Statement 0) := [(.windowDecl)]
def gapsEmpty : List String := ["", "", "", "", "", "", "", "", "", "", ""]
def expectedEmpty : List (Axiom 0) := []
theorem acceptEmpty : check sourceEmpty namesEmpty stmtsEmpty gapsEmpty = true := by decide
theorem compileEmpty : compileTBox stmtsEmpty = expectedEmpty := by decide
#print axioms acceptEmpty
#print axioms compileEmpty

-- Exact-text and semantic drift; both are valid documents on their own.
theorem rejectDrift : check sourceB_drift namesB stmtsB gapsB = false := by decide
theorem rejectExtra : check (sourceBase ++ "junk") namesBase stmtsBase gapsBase = false := by decide
theorem rejectMissingGap : check sourceBase namesBase stmtsBase (gapsBase.drop 1) = false := by decide
theorem rejectDuplicateClass : check sourceBase ["A", "A", "C"] stmtsBase gapsBase = false := by decide
theorem rejectWrongWindow : check sourceBase namesBase ((.windowDecl : Statement 3) :: stmtsBase) gapsBase = false := by decide
theorem rejectInvalidGroup : SurfaceExpr.valid (.andMore (.atom 0) (.atom 1) : SurfaceExpr 3) = false := by decide
def mergedSource : String := "Prefix(:=<urn:beacon-ontology-assurance#>)\nOntology(Declaration(Class(:A))SubClassOf(ObjectIntersectionOf(:A :BObjectUnionOf(:A :C :B)) ObjectComplementOf(:C))Declaration(NamedIndividual(:window))Declaration(Class(:B))Declaration(Class(:C))EquivalentClasses(:C ObjectUnionOf(:A :B :C :A)))"
def mergedGaps : List String := ["", "", "", "", "", "", "", "", "", "", "", "", "", "", " ", "", "", "", " ", " ", "", "", " ", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", "", " ", "", "", " ", " ", " ", "", "", "", ""]
theorem rejectMergedTokens : check mergedSource namesNary stmtsNary mergedGaps = false := by decide
#print axioms rejectDrift
#print axioms rejectExtra
#print axioms rejectMissingGap
#print axioms rejectDuplicateClass
#print axioms rejectWrongWindow
#print axioms rejectInvalidGroup
#print axioms rejectMergedTokens

end OntologyAssurance.OWL.InputBridge.Regression
