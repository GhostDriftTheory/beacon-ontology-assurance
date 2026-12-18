import BeaconFiniteClosure

/-! Research bridge for finite ontology interpretations, not a formalization of OWL.
    Core projection and Beacon bridge (verification status in release report).
-/
namespace OntologyAssurance
open BeaconFiniteClosure
open ResponsibilityOS.ObservationClosure

/-- Exact prospective observation: a deterministic observation has a decoder iff
    its fibers do not collapse two different required answers. -/
theorem observation_decoder_iff {W O : Type} (observe : W → O) (answer : W → Bool) :
    (∃ decode : O → Bool, ∀ w, decode (observe w) = answer w) ↔
      ∀ u v, observe u = observe v → answer u = answer v := by
  classical
  constructor
  · rintro ⟨decode, hd⟩ u v h
    calc
      answer u = decode (observe u) := (hd u).symm
      _ = decode (observe v) := congrArg decode h
      _ = answer v := hd v
  · intro sep
    let decode : O → Bool := fun o =>
      if h : ∃ w, observe w = o then answer (Classical.choose h) else false
    refine ⟨decode, ?_⟩
    intro w
    have h : ∃ u, observe u = observe w := ⟨w, rfl⟩
    change (if h' : ∃ u, observe u = observe w then answer (Classical.choose h') else false) = answer w
    rw [dif_pos h]
    exact sep _ _ (Classical.choose_spec h)

/-- The actual upstream theorem, specialized to deterministic ontology reports.
    Future distinctions, rather than current PASS alone, must be preserved. -/
theorem finite_ontology_report_iff {S A Q O : Type} (m : Semantics S A Q)
    (view : S → O) (s0 : S) :
    (∃ n, Nonempty (Realizer m (fun s o => view s = o) n)) ↔
    FiniteIndex m ∧ (∀ s t, view s = view t → FutureEq m s t) := by
  rw [finite_realizer_iff m (fun s o => view s = o) s0]
  constructor
  · rintro ⟨finite, sep⟩
    exact ⟨finite, fun s t h => sep s t (view t) h rfl⟩
  · rintro ⟨finite, sep⟩
    refine ⟨finite, ?_⟩
    intro s t o hs ht
    exact sep s t (hs.trans ht.symm)

structure Profile (V E : Type) where
  value : V
  accepted : List E

/-- Retained evidence is conjunctive; absence from the retained set is not a negated fact. -/
def Can {V E : Type} (ps : List (Profile V E)) (v : V) (K : List E) : Prop :=
  ∃ p ∈ ps, p.value = v ∧ ∀ e ∈ K, e ∈ p.accepted

def Covers {V E : Type} (a b : Profile V E) : Prop :=
  a.value = b.value ∧ ∀ e ∈ a.accepted, e ∈ b.accepted

def MutualCover {V E : Type} (ps qs : List (Profile V E)) : Prop :=
  (∀ p ∈ ps, ∃ q ∈ qs, Covers p q) ∧
  (∀ q ∈ qs, ∃ p ∈ ps, Covers q p)

/-- Exact transfer criterion for all candidate values and all retained contexts.
    This is weaker than identical profile lists. Finite maximal masks are its canonical form. -/
theorem candidate_semantics_iff {V E : Type} (ps qs : List (Profile V E)) :
    (∀ v K, Can ps v K ↔ Can qs v K) ↔ MutualCover ps qs := by
  constructor
  · intro h
    constructor
    · intro p hp
      have possible : Can ps p.value p.accepted := ⟨p, hp, rfl, fun _ he => he⟩
      obtain ⟨q, hq, hv, he⟩ := (h p.value p.accepted).mp possible
      exact ⟨q, hq, hv.symm, he⟩
    · intro q hq
      have possible : Can qs q.value q.accepted := ⟨q, hq, rfl, fun _ he => he⟩
      obtain ⟨p, hp, hv, he⟩ := (h q.value q.accepted).mpr possible
      exact ⟨p, hp, hv.symm, he⟩
  · rintro ⟨forward, backward⟩ v K
    constructor
    · rintro ⟨p, hp, hv, he⟩
      obtain ⟨q, hq, huv, hue⟩ := forward p hp
      exact ⟨q, hq, huv.symm.trans hv, fun e hk => hue e (he e hk)⟩
    · rintro ⟨q, hq, hv, he⟩
      obtain ⟨p, hp, huv, hue⟩ := backward q hq
      exact ⟨p, hp, huv.symm.trans hv, fun e hk => hue e (he e hk)⟩

/-- Compile an admissible interpretation to its joint value/evidence profile. -/
def compileProfile {W V E : Type} (catalog : List E) (score : W → V)
    (accepts : E → W → Bool) (w : W) : Profile V E :=
  ⟨score w, catalog.filter (fun e => accepts e w)⟩

/-- Exact candidate preservation, without requiring a one-to-one ontology mapping.
    The exact equivalence uses retained evidence from the declared catalog
    (the forward implication itself does not need that restriction). -/
theorem compiled_candidate_exact {W V E : Type} (ws : List W) (catalog : List E)
    (score : W → V) (accepts : E → W → Bool) (v : V) (K : List E)
    (inCatalog : ∀ e ∈ K, e ∈ catalog) :
    Can (ws.map (compileProfile catalog score accepts)) v K ↔
      ∃ w ∈ ws, score w = v ∧ ∀ e ∈ K, accepts e w = true := by
  constructor
  · rintro ⟨p, hp, hv, he⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    refine ⟨w, hw, hv, ?_⟩
    intro e hk
    exact (List.mem_filter.mp (he e hk)).2
  · rintro ⟨w, hw, hv, he⟩
    refine ⟨compileProfile catalog score accepts w, List.mem_map.mpr ⟨w, hw, rfl⟩, hv, ?_⟩
    intro e hk
    exact List.mem_filter.mpr ⟨inCatalog e hk, he e hk⟩

private theorem any_true_iff {W : Type} (f : W → Bool) (xs : List W) :
    xs.any f = true ↔ ∃ w ∈ xs, f w = true := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.any, Bool.or_eq_true, ih]
    constructor
    · rintro (ha | ⟨w, hw, hf⟩)
      · exact ⟨a, by simp, ha⟩
      · exact ⟨w, by simp [hw], hf⟩
    · rintro ⟨w, hw, hf⟩
      rcases List.mem_cons.mp hw with h | h
      · subst w; exact Or.inl hf
      · exact Or.inr ⟨w, h, hf⟩

private theorem any_map_eq {W P : Type} (xs : List W) (f : W → P) (q : P → Bool) :
    (xs.map f).any q = xs.any (fun x => q (f x)) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (q (f a) || (rest.map f).any q) = (q (f a) || rest.any (fun x => q (f x)))
    rw [ih]

/-- Direct bridge from an ontology interpretation mapping to the existing evidence evaluator. -/
theorem review_projection {W P E : Type} (xs : List W) (f : W → P)
    (accepts : E → P → Bool) (good : P → Bool) (live : List E) :
    review (xs.map f) accepts good live =
      review xs (fun e w => accepts e (f w)) (fun w => good (f w)) live := by
  simp only [review, goodPossible, badPossible, any_map_eq] <;> rfl

def profileAccept {V E : Type} [DecidableEq E] (e : E) (p : Profile V E) : Bool :=
  decide (e ∈ p.accepted)

theorem profile_live_iff {V E : Type} [DecidableEq E]
    (p : Profile V E) (K : List E) :
    possible profileAccept K p = true ↔ ∀ e ∈ K, e ∈ p.accepted := by
  simp [possible, profileAccept, List.all_eq_true]

theorem good_possible_iff {V E : Type} [DecidableEq E] (ps : List (Profile V E))
    (good : V → Bool) (K : List E) :
    goodPossible ps profileAccept (fun p => good p.value) K = true ↔
      ∃ v, Can ps v K ∧ good v = true := by
  unfold goodPossible
  rw [any_true_iff]
  constructor
  · rintro ⟨p, hp, h⟩
    have h' : possible profileAccept K p = true ∧ good p.value = true := by simpa using h
    exact ⟨p.value, ⟨p, hp, rfl, (profile_live_iff p K).mp h'.1⟩, h'.2⟩
  · rintro ⟨v, ⟨p, hp, hv, he⟩, hg⟩
    refine ⟨p, hp, ?_⟩
    simp [(profile_live_iff p K).mpr he, hv, hg]

theorem bool_equal_of_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem good_transfer {V E : Type} [DecidableEq E] (ps qs : List (Profile V E))
    (h : MutualCover ps qs) (good : V → Bool) (K : List E) :
    goodPossible ps profileAccept (fun p => good p.value) K =
    goodPossible qs profileAccept (fun p => good p.value) K := by
  apply bool_equal_of_true_iff
  rw [good_possible_iff, good_possible_iff]
  have heq := (candidate_semantics_iff ps qs).mpr h
  constructor
  · rintro ⟨v, hv, hg⟩; exact ⟨v, (heq v K).mp hv, hg⟩
  · rintro ⟨v, hv, hg⟩; exact ⟨v, (heq v K).mpr hv, hg⟩

/-- Transfer all four verdicts across any ontology pair satisfying mutual coverage. -/
theorem four_verdict_transfer {V E : Type} [DecidableEq E] (ps qs : List (Profile V E))
    (h : MutualCover ps qs) (good : V → Bool) (K : List E) :
    review ps profileAccept (fun p => good p.value) K =
      review qs profileAccept (fun p => good p.value) K := by
  have hg := good_transfer ps qs h good K
  have hb := good_transfer ps qs h (fun v => !good v) K
  unfold review
  exact (verdict_exact_iff _ _ _ _).mpr ⟨hg, hb⟩

inductive Rule where
  | wide | strict
  deriving DecidableEq, Repr

def required (rule : Rule) (c : Int) : Bool :=
  match rule with
  | .wide => decide (c ≤ 1)
  | .strict => decide (c = 0)

def numericClaim {n : Nat} (rule : Rule) (t : Nat) (w : Lifecycle.CyberWorld n) : Prop :=
  match rule with
  | .wide => Lifecycle.cyberClaim t w
  | .strict => ∀ i ∈ List.range 2, 2 * mag (w.x (t+1) i) ≤ w.d

/-- Semantic mapping must correspond to the physical impulse count; the numerical
    conclusion is obtained from the actual upstream Beacon residual theorems. -/
theorem beacon_goal_exact {n : Nat} (rule : Rule) (t : Nat) (ht : t < n)
    (w : Lifecycle.CyberWorld n) (c : Int) (link : c = w.c t) :
    required rule c = true ↔ numericClaim rule t w := by
  subst c
  cases rule with
  | wide => exact Lifecycle.cyber_bridge t ht w
  | strict =>
    have h := beacon_cyber_zero_window_exact w.M w.x w.c w.d n w.positive w.boxes w.initial w.bits w.step t ht
    simpa [required, numericClaim] using h.symm

/-- A projected PASS is nonvacuous and implies the actual Beacon claim on every
    admitted compatible world. The semantic/physical correspondence is a premise. -/
theorem projected_beacon_pass {P E : Type} {n : Nat} (rule : Rule) (t : Nat) (ht : t < n)
    (ws : List (Lifecycle.CyberWorld n)) (view : Lifecycle.CyberWorld n → P)
    (score : P → Int) (accepts : E → P → Bool) (live : List E)
    (link : ∀ w ∈ ws, score (view w) = w.c t)
    (h : review (ws.map view) accepts (fun p => required rule (score p)) live = .pass) :
    (∃ w ∈ ws, possible (fun e w => accepts e (view w)) live w = true) ∧
    (∀ w ∈ ws, possible (fun e w => accepts e (view w)) live w = true → numericClaim rule t w) := by
  have heq := review_projection ws view accepts (fun p => required rule (score p)) live
  have hraw := heq.symm.trans h
  obtain ⟨existence, allGood⟩ := (pass_iff ws (fun e w => accepts e (view w))
    (fun w => required rule (score (view w))) live).mp hraw
  refine ⟨existence, ?_⟩
  intro w hw hLive
  exact (beacon_goal_exact rule t ht w (score (view w)) (link w hw)).mp (allGood w hw hLive)

/-- Responsibility preservation uses the actual upstream enrollment function. -/
theorem ontology_recheck_old_duty (old : ResponsibilityOS.Lineage.Epoch)
    (d : ResponsibilityOS.Lineage.Duty) (same : d.generation = old.generation)
    (v : Verdict) (e : ResponsibilityOS.Lineage.Duty) (he : e ∈ old.duties) :
    e ∈ (Lifecycle.enroll old d same v).duties :=
  Lifecycle.old_preserved old d same v e he

-- Finite class-membership fixture: two propositions correspond to two input bits.
def bitCount (a b : Bool) : Int := (if a then 1 else 0) + (if b then 1 else 0)

theorem joint_discriminator (a b : Bool) :
    required .wide (bitCount a b) = !(a && b) := by
  cases a <;> cases b <;> decide

theorem idle_discriminator (a b : Bool) :
    required .strict (bitCount a b) = !(a || b) := by
  cases a <;> cases b <;> decide

theorem joint_cannot_decode_strict :
    ¬ ∃ decode : Bool → Bool, ∀ a b, decode (a && b) = required .strict (bitCount a b) := by
  rintro ⟨decode, h⟩
  have z := h false false
  have o := h true false
  change decode false = true at z
  change decode false = false at o
  rw [z] at o
  contradiction

#print axioms observation_decoder_iff
#print axioms finite_ontology_report_iff
#print axioms candidate_semantics_iff
#print axioms compiled_candidate_exact
#print axioms review_projection
#print axioms four_verdict_transfer
#print axioms beacon_goal_exact
#print axioms projected_beacon_pass
#print axioms ontology_recheck_old_duty
#print axioms joint_discriminator
#print axioms idle_discriminator
#print axioms joint_cannot_decode_strict
end OntologyAssurance
