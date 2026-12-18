import OntologyAssurance

/-!
Exact local abstraction of a specified OWL 2 Direct Semantics fragment:
named classes, intersection, union, complement, binary subclass/equivalence,
and class-expression assertions about ONE named individual.
No roles, quantifiers, cardinalities, datatypes, imports or other individuals.
The input is the typed abstract syntax, not arbitrary OWL text.
-/
namespace OntologyAssurance.OWL

inductive Expr (n : Nat) where
  | atom (index : Fin n)
  | neg (e : Expr n)
  | inter (a b : Expr n)
  | union (a b : Expr n)
  deriving DecidableEq, Repr

inductive Axiom (n : Nat) where
  | sub (a b : Expr n)
  | equiv (a b : Expr n)
  deriving DecidableEq, Repr

abbrev Assignment (n : Nat) := Fin n → Bool

/-- A model may have an arbitrary (possibly infinite) object domain.
The named element ensures the domain is inhabited. -/
structure Interpretation (n : Nat) (D : Type) where
  window : D
  member : Fin n → D → Prop

def Expr.holds {n : Nat} {D : Type} (I : Interpretation n D) (x : D) : Expr n → Prop
  | .atom i => I.member i x
  | .neg e => ¬ e.holds I x
  | .inter a b => a.holds I x ∧ b.holds I x
  | .union a b => a.holds I x ∨ b.holds I x

def Axiom.holds {n : Nat} {D : Type} (I : Interpretation n D) : Axiom n → Prop
  | .sub a b => ∀ x, a.holds I x → b.holds I x
  | .equiv a b => ∀ x, a.holds I x ↔ b.holds I x

def Satisfies {n : Nat} {D : Type} (I : Interpretation n D) (T : List (Axiom n)) : Prop :=
  ∀ ax ∈ T, ax.holds I

def Expr.eval {n : Nat} (a : Assignment n) : Expr n → Bool
  | .atom i => a i
  | .neg e => !e.eval a
  | .inter x y => x.eval a && y.eval a
  | .union x y => x.eval a || y.eval a

def Axiom.eval {n : Nat} (a : Assignment n) : Axiom n → Bool
  | .sub x y => !x.eval a || y.eval a
  | .equiv x y => x.eval a == y.eval a

def localOK {n : Nat} (T : List (Axiom n)) (a : Assignment n) : Bool :=
  T.all (Axiom.eval a)

noncomputable def assignmentAt {n : Nat} {D : Type}
    (I : Interpretation n D) (x : D) : Assignment n := by
  classical
  exact fun i => decide (I.member i x)

/-- Truth of every supported class expression is preserved, in both directions,
at ANY object of an arbitrary direct-semantics interpretation. -/
theorem expr_eval_exact {n : Nat} {D : Type} (I : Interpretation n D)
    (x : D) (e : Expr n) : e.eval (assignmentAt I x) = true ↔ e.holds I x := by
  classical
  induction e with
  | atom i => simp [Expr.eval, Expr.holds, assignmentAt]
  | neg e ih =>
    cases h : e.eval (assignmentAt I x) <;> simp_all [Expr.eval, Expr.holds]
  | inter a b ha hb => simp [Expr.eval, Expr.holds, ha, hb]
  | union a b ha hb => simp [Expr.eval, Expr.holds, ha, hb]

/-- Boolean evaluation of a local TBox constraint is exactly its pointwise
direct-semantics condition; the global axiom additionally quantifies all objects. -/
theorem axiom_eval_exact {n : Nat} {D : Type} (I : Interpretation n D) (x : D)
    (ax : Axiom n) : ax.eval (assignmentAt I x) = true ↔
      match ax with
      | .sub a b => a.holds I x → b.holds I x
      | .equiv a b => a.holds I x ↔ b.holds I x := by
  classical
  cases ax with
  | sub a b =>
    have ha := expr_eval_exact I x a
    have hb := expr_eval_exact I x b
    cases va : a.eval (assignmentAt I x) <;> cases vb : b.eval (assignmentAt I x) <;>
      simp_all [Axiom.eval]
  | equiv a b =>
    have ha := expr_eval_exact I x a
    have hb := expr_eval_exact I x b
    cases va : a.eval (assignmentAt I x) <;> cases vb : b.eval (assignmentAt I x) <;>
      simp_all [Axiom.eval]

theorem interpretation_local_ok {n : Nat} {D : Type} (I : Interpretation n D)
    (T : List (Axiom n)) (h : Satisfies I T) (x : D) :
    localOK T (assignmentAt I x) = true := by
  apply List.all_eq_true.mpr
  intro ax hm
  have hx := h ax hm
  cases ax with
  | sub a b => exact (axiom_eval_exact I x (.sub a b)).mpr (hx x)
  | equiv a b => exact (axiom_eval_exact I x (.equiv a b)).mpr (hx x)

/-- Every Boolean assignment extends to an actual singleton-domain interpretation. -/
def singleton {n : Nat} (a : Assignment n) : Interpretation n Unit :=
  ⟨(), fun i _ => a i = true⟩

theorem singleton_assignment {n : Nat} (a : Assignment n) :
    assignmentAt (singleton a) () = a := by
  classical
  funext i
  cases h : a i <;> simp [assignmentAt, singleton, h]

theorem singleton_satisfies {n : Nat} (a : Assignment n) (T : List (Axiom n))
    (h : localOK T a = true) : Satisfies (singleton a) T := by
  intro ax hm
  have hax := List.all_eq_true.mp h ax hm
  have hlocal : ax.eval (assignmentAt (singleton a) ()) = true := by
    rw [singleton_assignment]
    exact hax
  have hpt := (axiom_eval_exact (singleton a) () ax).mp hlocal
  cases ax with
  | sub e f => intro x; cases x; exact hpt
  | equiv e f => intro x; cases x; exact hpt

/-- Executable enumeration of all Boolean assignments over n class names. -/
def assignments : (n : Nat) → List (Assignment n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 => (assignments n).flatMap (fun a => [Fin.cases false a, Fin.cases true a])

theorem all_assignments (n : Nat) (a : Assignment n) : a ∈ assignments n := by
  induction n with
  | zero =>
    have h : a = (fun i : Fin 0 => Fin.elim0 i) := by
      funext i
      exact Fin.elim0 i
    simp [assignments, h]
  | succ n ih =>
    rw [assignments, List.mem_flatMap]
    let tail : Assignment n := fun i => a i.succ
    refine ⟨tail, ih tail, ?_⟩
    have h : a = Fin.cases (a 0) tail := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    cases hb : a 0 with
    | false => exact List.mem_cons.mpr (Or.inl (h.trans (by rw [hb])))
    | true => exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (h.trans (by rw [hb])))))

def models {n : Nat} (T : List (Axiom n)) : List (Assignment n) :=
  (assignments n).filter (localOK T)

theorem mem_models_iff {n : Nat} (T : List (Axiom n)) (a : Assignment n) :
    a ∈ models T ↔ localOK T a = true := by
  simp [models, all_assignments]

/-- Exact coverage, with independently constructed concrete realization.
A satisfying local assignment is neither a spurious nor a missing OWL model
at the named individual in the declared fragment. -/
theorem owl_model_projection_exact {n : Nat} (T : List (Axiom n)) (a : Assignment n) :
    a ∈ models T ↔ ∃ (D : Type) (I : Interpretation n D),
      Satisfies I T ∧ assignmentAt I I.window = a := by
  constructor
  · intro hm
    exact ⟨Unit, singleton a, singleton_satisfies a T ((mem_models_iff T a).mp hm),
      singleton_assignment a⟩
  · rintro ⟨D, I, hT, ha⟩
    rw [← ha, mem_models_iff]
    exact interpretation_local_ok I T hT I.window

/-- Evidence assertions constrain the named object; a missing assertion imposes
no condition. A complement expression is an explicit negative assertion. -/
def localEvidence {n : Nat} (K : List (Expr n)) (a : Assignment n) : Prop :=
  ∀ e ∈ K, e.eval a = true

def modelEvidence {n : Nat} {D : Type} (I : Interpretation n D) (K : List (Expr n)) : Prop :=
  ∀ e ∈ K, e.holds I I.window

theorem owl_evidence_projection_exact {n : Nat} (T : List (Axiom n))
    (K : List (Expr n)) (a : Assignment n) :
    (a ∈ models T ∧ localEvidence K a) ↔
      ∃ (D : Type) (I : Interpretation n D), Satisfies I T ∧
        modelEvidence I K ∧ assignmentAt I I.window = a := by
  constructor
  · rintro ⟨hm, he⟩
    obtain ⟨D, I, hT, ha⟩ := (owl_model_projection_exact T a).mp hm
    refine ⟨D, I, hT, ?_, ha⟩
    intro e hm
    apply (expr_eval_exact I I.window e).mp
    rw [ha]
    exact he e hm
  · rintro ⟨D, I, hT, he, ha⟩
    refine ⟨(owl_model_projection_exact T a).mpr ⟨D, I, hT, ha⟩, ?_⟩
    intro e hm
    rw [← ha]
    exact (expr_eval_exact I I.window e).mpr (he e hm)

#print axioms expr_eval_exact
#print axioms axiom_eval_exact
#print axioms interpretation_local_ok
#print axioms singleton_assignment
#print axioms singleton_satisfies
#print axioms all_assignments
#print axioms mem_models_iff
#print axioms owl_model_projection_exact
#print axioms owl_evidence_projection_exact

end OntologyAssurance.OWL
