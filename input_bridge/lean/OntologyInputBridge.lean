import OntologySemantics

/-! Source certificate checker for Lean 4.19.0. The seven proof scripts are
compiled and axiom-audited in the local verification record. Not a
verified implementation of Python or a complete parser for OWL 2. -/
namespace OntologyAssurance.OWL.InputBridge

inductive SurfaceExpr (n : Nat) where
  | atom (i : Fin n)
  | neg (e : SurfaceExpr n)
  | and2 (a b : SurfaceExpr n)
  | andMore (a b : SurfaceExpr n)
  | or2 (a b : SurfaceExpr n)
  | orMore (a b : SurfaceExpr n)
  deriving Repr

def SurfaceExpr.isAnd {n : Nat} : SurfaceExpr n → Bool
  | .and2 _ _ | .andMore _ _ => true
  | _ => false

def SurfaceExpr.isOr {n : Nat} : SurfaceExpr n → Bool
  | .or2 _ _ | .orMore _ _ => true
  | _ => false

def SurfaceExpr.valid {n : Nat} : SurfaceExpr n → Bool
  | .atom _ => true
  | .neg e => e.valid
  | .and2 a b | .or2 a b => a.valid && b.valid
  | .andMore a b => a.valid && b.valid && b.isAnd
  | .orMore a b => a.valid && b.valid && b.isOr

def SurfaceExpr.compile {n : Nat} : SurfaceExpr n → Expr n
  | .atom i => .atom i
  | .neg e => .neg e.compile
  | .and2 a b | .andMore a b => .inter a.compile b.compile
  | .or2 a b | .orMore a b => .union a.compile b.compile

/-- Direct surface interpretation. A More node is one operand followed by
an already grouped tail of the same connective (checked by valid). -/
def SurfaceExpr.holds {n : Nat} {D : Type} (I : Interpretation n D) (x : D) :
    SurfaceExpr n → Prop
  | .atom i => I.member i x
  | .neg e => ¬ e.holds I x
  | .and2 a b | .andMore a b => a.holds I x ∧ b.holds I x
  | .or2 a b | .orMore a b => a.holds I x ∨ b.holds I x

theorem surface_compile_exact {n : Nat} {D : Type} (I : Interpretation n D)
    (x : D) (e : SurfaceExpr n) : e.compile.holds I x ↔ e.holds I x := by
  induction e <;> simp [SurfaceExpr.compile, SurfaceExpr.holds, Expr.holds, *]

def nameAt {n : Nat} (names : List String) (i : Fin n) : String :=
  (names[i.val]?).getD ""

def SurfaceExpr.tokens {n : Nat} (names : List String) : SurfaceExpr n → List String
  | .atom i => [":" ++ nameAt names i]
  | .neg e => ["ObjectComplementOf", "("] ++ e.tokens names ++ [")"]
  | .and2 a b => ["ObjectIntersectionOf", "("] ++ a.tokens names ++ b.tokens names ++ [")"]
  | .andMore a b => ["ObjectIntersectionOf", "("] ++ a.tokens names ++ (b.tokens names).drop 2
  | .or2 a b => ["ObjectUnionOf", "("] ++ a.tokens names ++ b.tokens names ++ [")"]
  | .orMore a b => ["ObjectUnionOf", "("] ++ a.tokens names ++ (b.tokens names).drop 2

inductive Statement (n : Nat) where
  | classDecl (i : Fin n)
  | windowDecl
  | sub (a b : SurfaceExpr n)
  | equiv (a b : SurfaceExpr n)
  deriving Repr

def Statement.valid {n : Nat} : Statement n → Bool
  | .classDecl _ | .windowDecl => true
  | .sub a b | .equiv a b => a.valid && b.valid

def Statement.tokens {n : Nat} (names : List String) : Statement n → List String
  | .classDecl i => ["Declaration", "(", "Class", "(", ":" ++ nameAt names i, ")", ")"]
  | .windowDecl => ["Declaration", "(", "NamedIndividual", "(", ":window", ")", ")"]
  | .sub a b => ["SubClassOf", "("] ++ a.tokens names ++ b.tokens names ++ [")"]
  | .equiv a b => ["EquivalentClasses", "("] ++ a.tokens names ++ b.tokens names ++ [")"]

def Statement.toAxiom {n : Nat} : Statement n → Option (Axiom n)
  | .sub a b => some (.sub a.compile b.compile)
  | .equiv a b => some (.equiv a.compile b.compile)
  | _ => none

def Statement.holds {n : Nat} {D : Type} (I : Interpretation n D) : Statement n → Prop
  | .classDecl _ | .windowDecl => True
  | .sub a b => ∀ x, a.holds I x → b.holds I x
  | .equiv a b => ∀ x, a.holds I x ↔ b.holds I x

def compileTBox {n : Nat} (ss : List (Statement n)) : List (Axiom n) :=
  ss.filterMap Statement.toAxiom

theorem statement_compile_exact {n : Nat} {D : Type} (I : Interpretation n D)
    (s : Statement n) :
    (match s.toAxiom with | none => True | some a => a.holds I) ↔ s.holds I := by
  cases s <;> simp [Statement.toAxiom, Statement.holds, Axiom.holds, surface_compile_exact]

theorem tbox_compile_exact {n : Nat} {D : Type} (I : Interpretation n D)
    (ss : List (Statement n)) :
    Satisfies I (compileTBox ss) ↔ ∀ s ∈ ss, s.holds I := by
  constructor
  · intro h s hs
    apply (statement_compile_exact I s).mp
    cases ha : s.toAxiom with
    | none => simp [ha]
    | some ax =>
      have hm : ax ∈ compileTBox ss := by
        unfold compileTBox
        exact List.mem_filterMap.mpr ⟨s, hs, ha⟩
      simpa [ha] using h ax hm
  · intro h ax ha
    change ax ∈ ss.filterMap Statement.toAxiom at ha
    obtain ⟨s, hs, hax⟩ := List.mem_filterMap.mp ha
    have ht := (statement_compile_exact I s).mpr (h s hs)
    simpa [hax] using ht

def asciiLetter (c : Char) : Bool :=
  decide ((65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122))

def asciiDigit (c : Char) : Bool := decide (48 ≤ c.toNat ∧ c.toNat ≤ 57)

def validName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => asciiLetter c && cs.all (fun d => asciiLetter d || asciiDigit d)

def asciiWhite (c : Char) : Bool :=
  [9, 10, 11, 12, 13, 32].contains c.toNat

def classDecls {n : Nat} (ss : List (Statement n)) : List Nat :=
  ss.filterMap (fun s => match s with | .classDecl i => some i.val | _ => none)

def windowCount {n : Nat} (ss : List (Statement n)) : Nat :=
  (ss.filter (fun s => match s with | .windowDecl => true | _ => false)).length

def docOK {n : Nat} (names : List String) (ss : List (Statement n)) : Bool :=
  (names.length == n) && names.all validName && (names.eraseDups.length == n) &&
    !(names.contains "window") && (classDecls ss == List.range n) &&
    (windowCount ss == 1) && ss.all Statement.valid

def docTokens {n : Nat} (names : List String) (ss : List (Statement n)) : List String :=
  ["Ontology", "("] ++ ss.flatMap (Statement.tokens names) ++ [")"]

def fixedPrefix : String := "Prefix(:=<urn:beacon-ontology-assurance#>)\n"

/-- Interleave one whitespace gap before every token and one final gap.
The length check excludes the fallback branches in every accepted witness. -/
def weave : List String → List String → String
  | [], [g] => g
  | t :: ts, g :: gs => g ++ t ++ weave ts gs
  | _, _ => ""

/-- The source lexer greedily reads ASCII alphanumeric identifiers. Never
allow two expected tokens to merge at such a boundary. -/
def needsSeparator (left right : String) : Bool :=
  match left.toList.reverse, right.toList with
  | a :: _, b :: _ => (asciiLetter a || asciiDigit a) && (asciiLetter b || asciiDigit b)
  | _, _ => false

def boundaryTail (prev : String) : List String → List String → Bool
  | t :: ts, g :: gs => (!needsSeparator prev t || !(g == "")) && boundaryTail t ts gs
  | _, _ => true

def boundariesOK (ts gs : List String) : Bool :=
  match ts, gs with
  | t :: rest, _ :: tail => boundaryTail t rest tail
  | _, _ => true

def layoutOK (source : String) (ts gs : List String) : Bool :=
  (gs.length == ts.length + 1) && gs.all (fun g => g.toList.all asciiWhite) &&
    boundariesOK ts gs && (source == fixedPrefix ++ weave ts gs)

/-- A separate relational statement of what successful layout checking means. -/
def ExactLayout (source : String) (ts gs : List String) : Prop :=
  gs.length = ts.length + 1 ∧ (∀ g ∈ gs, g.toList.all asciiWhite = true) ∧
    boundariesOK ts gs = true ∧ source = fixedPrefix ++ weave ts gs

theorem layout_exact (source : String) (ts gs : List String) :
    layoutOK source ts gs = true ↔ ExactLayout source ts gs := by
  simp [layoutOK, ExactLayout, List.all_eq_true, and_assoc]

def check {n : Nat} (source : String) (names : List String)
    (ss : List (Statement n)) (gs : List String) : Bool :=
  docOK names ss && layoutOK source (docTokens names ss) gs

theorem accepted_source {n : Nat} (source : String) (names : List String)
    (ss : List (Statement n)) (gs : List String) (h : check source names ss gs = true) :
    docOK names ss = true ∧ ExactLayout source (docTokens names ss) gs := by
  have hh : docOK names ss = true ∧ layoutOK source (docTokens names ss) gs = true := by
    simpa [check] using h
  exact ⟨hh.1, (layout_exact source (docTokens names ss) gs).mp hh.2⟩

/-- Consume only this returned TBox in Lean; do not reparse the source for
subsequent assurance decisions. The name table is part of the context. -/
def checkedTBox {n : Nat} (source : String) (names : List String)
    (ss : List (Statement n)) (gs : List String) : Option (List (Axiom n)) :=
  if check source names ss gs then some (compileTBox ss) else none

theorem checkedTBox_sound {n : Nat} (source : String) (names : List String)
    (ss : List (Statement n)) (gs : List String) (T : List (Axiom n))
    (h : checkedTBox source names ss gs = some T) :
    (docOK names ss = true ∧ ExactLayout source (docTokens names ss) gs) ∧
      T = compileTBox ss := by
  by_cases hc : check source names ss gs = true
  · have he : compileTBox ss = T := by simpa [checkedTBox, hc] using h
    exact ⟨accepted_source source names ss gs hc, he.symm⟩
  · simp [checkedTBox, hc] at h

/-- Reuses the existing arbitrary-domain and retained-evidence theorem.
No new assumption about physical grounding, Python evaluation or ABox text. -/
theorem accepted_surface_projection {n : Nat} (source : String) (names : List String)
    (ss : List (Statement n)) (gs : List String) (T : List (Axiom n))
    (K : List (Expr n)) (a : Assignment n)
    (h : checkedTBox source names ss gs = some T) :
    (docOK names ss = true ∧ ExactLayout source (docTokens names ss) gs) ∧
    ((a ∈ models T ∧ localEvidence K a) ↔
      ∃ (D : Type) (I : Interpretation n D), (∀ s ∈ ss, s.holds I) ∧
        modelEvidence I K ∧ assignmentAt I I.window = a) := by
  obtain ⟨hs, he⟩ := checkedTBox_sound source names ss gs T h
  refine ⟨hs, ?_⟩
  subst T
  constructor
  · intro hl
    obtain ⟨D, I, hT, hK, ha⟩ := (owl_evidence_projection_exact (compileTBox ss) K a).mp hl
    exact ⟨D, I, (tbox_compile_exact I ss).mp hT, hK, ha⟩
  · rintro ⟨D, I, hT, hK, ha⟩
    exact (owl_evidence_projection_exact (compileTBox ss) K a).mpr
      ⟨D, I, (tbox_compile_exact I ss).mpr hT, hK, ha⟩

#print axioms surface_compile_exact
#print axioms statement_compile_exact
#print axioms tbox_compile_exact
#print axioms layout_exact
#print axioms accepted_source
#print axioms checkedTBox_sound
#print axioms accepted_surface_projection

end OntologyAssurance.OWL.InputBridge
