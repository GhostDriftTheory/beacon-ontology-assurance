import OntologySemantics

/-! Coarsest goal-relative evidence semantics, not lossless reconstruction of
all value possibilities, original ontology triples, or responsibility records. -/

namespace OntologyAssurance
open BeaconFiniteClosure

def answer {V E : Type} [DecidableEq E] (ps : List (Profile V E))
    (q : V → Bool) (K : List E) : Verdict :=
  review ps profileAccept (fun p => q p.value) K

def bucket {V E : Type} (q : V → Bool) (ps : List (Profile V E)) :
    List (Profile Bool E) :=
  ps.map (fun p => ⟨q p.value, p.accepted⟩)

theorem answer_bucket_exact {V E : Type} [DecidableEq E] (ps : List (Profile V E))
    (q : V → Bool) (K : List E) :
    answer ps q K = answer (bucket q ps) id K := by
  symm
  exact review_projection ps (fun p => (⟨q p.value, p.accepted⟩ : Profile Bool E))
    profileAccept (fun p => p.value) K

private theorem possible_bucket_true {E : Type} [DecidableEq E]
    (ps : List (Profile Bool E)) (K : List E) :
    goodPossible ps profileAccept (fun p => p.value) K = true ↔ Can ps true K := by
  change goodPossible ps profileAccept (fun p => id p.value) K = true ↔ _
  rw [good_possible_iff ps id K]
  constructor
  · rintro ⟨v, hc, hv⟩; exact (show v = true from hv) ▸ hc
  · intro h; exact ⟨true, h, rfl⟩

private theorem possible_bucket_false {E : Type} [DecidableEq E]
    (ps : List (Profile Bool E)) (K : List E) :
    badPossible ps profileAccept (fun p => p.value) K = true ↔ Can ps false K := by
  change goodPossible ps profileAccept (fun p => !p.value) K = true ↔ _
  rw [good_possible_iff]
  constructor
  · rintro ⟨v, hc, hv⟩
    cases v <;> simp_all
  · intro h; exact ⟨false, h, rfl⟩

/-- Necessity includes both witness polarities, not just the current PASS.
The catalogue can be restricted to valid K as long as each retained mask is
within it: an unknown ID cannot occur in any accepted mask. -/
theorem bool_bucket_equivalence_iff {E : Type} [DecidableEq E]
    (ps qs : List (Profile Bool E)) :
    (∀ K, answer ps id K = answer qs id K) ↔ MutualCover ps qs := by
  constructor
  · intro h
    apply (candidate_semantics_iff ps qs).mp
    intro v K
    have eq := (verdict_exact_iff _ _ _ _).mp (h K)
    cases v with
    | false =>
      rw [← possible_bucket_false ps K, ← possible_bucket_false qs K]
      rw [show badPossible ps profileAccept (fun p => p.value) K =
        badPossible qs profileAccept (fun p => p.value) K from eq.2]
    | true =>
      rw [← possible_bucket_true ps K, ← possible_bucket_true qs K]
      rw [show goodPossible ps profileAccept (fun p => p.value) K =
        goodPossible qs profileAccept (fun p => p.value) K from eq.1]
  · intro h K
    exact four_verdict_transfer ps qs h id K

/-- Exact equivalence for an arbitrary declared family of questions under every
retained-evidence context. Bucket coverage need not preserve all candidate values. -/
theorem goal_equivalence_iff {V E Q : Type} [DecidableEq E]
    (ps qs : List (Profile V E)) (query : Q → V → Bool) :
    (∀ q K, answer ps (query q) K = answer qs (query q) K) ↔
      ∀ q, MutualCover (bucket (query q) ps) (bucket (query q) qs) := by
  constructor
  · intro h q
    apply (bool_bucket_equivalence_iff _ _).mp
    intro K
    rw [← answer_bucket_exact ps (query q) K, ← answer_bucket_exact qs (query q) K]
    exact h q K
  · intro h q K
    rw [answer_bucket_exact ps (query q) K, answer_bucket_exact qs (query q) K]
    exact (bool_bucket_equivalence_iff _ _).mpr (h q) K

theorem covers_refl {V E : Type} (p : Profile V E) : Covers p p :=
  ⟨rfl, fun _ h => h⟩

theorem covers_trans {V E : Type} {a b c : Profile V E}
    (hab : Covers a b) (hbc : Covers b c) : Covers a c :=
  ⟨hab.1.trans hbc.1, fun e h => hbc.2 e (hab.2 e h)⟩

def Maximal {V E : Type} (ps : List (Profile V E)) (p : Profile V E) : Prop :=
  p ∈ ps ∧ ∀ q ∈ ps, Covers p q → Covers q p

/-- A finite preorder has a maximal element above each member; no cardinality
argument about list length is needed, so duplicate IDs and order cannot affect it. -/
theorem finite_maximal_above {A : Type} (R : A → A → Prop)
    (refl : ∀ x, R x x) (trans : ∀ {x y z}, R x y → R y z → R x z)
    (xs : List A) (x : A) (hx : x ∈ xs) :
    ∃ m ∈ xs, R x m ∧ ∀ y ∈ xs, R m y → R y m := by
  classical
  induction xs generalizing x with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | htail
    · by_cases ha : ∃ y ∈ xs, R x y
      · obtain ⟨y, hy, hay⟩ := ha
        obtain ⟨m, hm, hym, hmax⟩ := ih y hy
        have ham := trans hay hym
        refine ⟨m, List.mem_cons_of_mem x hm, ham, ?_⟩
        intro z hz hmz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ham
        · exact hmax z hz hmz
      · refine ⟨x, by simp, refl x, ?_⟩
        intro z hz haz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact refl _
        · exact False.elim (ha ⟨z, hz, haz⟩)
    · obtain ⟨m, hm, hxm, hmax⟩ := ih x htail
      by_cases hma : R m a
      · by_cases ham : R a m
        · refine ⟨m, List.mem_cons_of_mem a hm, hxm, ?_⟩
          intro z hz hmz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ham
          · exact hmax z hz hmz
        · refine ⟨a, by simp, trans hxm hma, ?_⟩
          intro z hz haz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact refl _
          · exact trans (hmax z hz (trans hma haz)) hma
      · refine ⟨m, List.mem_cons_of_mem a hm, hxm, ?_⟩
        intro z hz hmz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact False.elim (hma hmz)
        · exact hmax z hz hmz

theorem maximal_above {V E : Type} (ps : List (Profile V E))
    (p : Profile V E) (hp : p ∈ ps) : ∃ q, Maximal ps q ∧ Covers p q := by
  obtain ⟨q, hq, hpq, hmax⟩ := finite_maximal_above Covers covers_refl
    (fun h₁ h₂ => covers_trans h₁ h₂) ps p hp
  exact ⟨q, ⟨hq, hmax⟩, hpq⟩

def coversBool {V E : Type} [DecidableEq V] [DecidableEq E]
    (a b : Profile V E) : Bool :=
  decide (a.value = b.value) && a.accepted.all (fun e => decide (e ∈ b.accepted))

theorem coversBool_iff {V E : Type} [DecidableEq V] [DecidableEq E]
    (a b : Profile V E) : coversBool a b = true ↔ Covers a b := by
  simp [coversBool, Covers, List.all_eq_true]

def maximalProfiles {V E : Type} [DecidableEq V] [DecidableEq E]
    (ps : List (Profile V E)) : List (Profile V E) :=
  ps.filter (fun p => !(ps.any (fun q => coversBool p q && !coversBool q p)))

theorem mem_maximalProfiles_iff {V E : Type} [DecidableEq V] [DecidableEq E]
    (ps : List (Profile V E)) (p : Profile V E) :
    p ∈ maximalProfiles ps ↔ Maximal ps p := by
  rw [maximalProfiles, List.mem_filter]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro q hq hcov
    by_cases hback : Covers q p
    · exact hback
    · have hbad : ps.any (fun q => coversBool p q && !coversBool q p) = true :=
        List.any_eq_true.mpr ⟨q, hq, by
          have hf : coversBool q p = false := Bool.eq_false_iff.mpr (fun h =>
            hback ((coversBool_iff q p).mp h))
          simp [(coversBool_iff p q).mpr hcov, hf]⟩
      simp [hbad] at h
  · rintro ⟨hp, hmax⟩
    refine ⟨hp, ?_⟩
    have hf : ps.any (fun q => coversBool p q && !coversBool q p) = false := by
      apply List.any_eq_false.mpr
      intro q hq h
      have h' : coversBool p q = true ∧ coversBool q p = false := by simpa using h
      have back := (coversBool_iff q p).mpr (hmax q hq ((coversBool_iff p q).mp h'.1))
      simp [back] at h'
    simp [hf]

/-- Finite executable canonical reduction, modulo equivalent masks, keeps exact
existential candidates under all positive retention contexts. -/
theorem maximalProfiles_cover {V E : Type} [DecidableEq V] [DecidableEq E]
    (ps : List (Profile V E)) : MutualCover ps (maximalProfiles ps) := by
  constructor
  · intro p hp
    obtain ⟨q, hq, hpq⟩ := maximal_above ps p hp
    exact ⟨q, (mem_maximalProfiles_iff ps q).mpr hq, hpq⟩
  · intro q hq
    exact ⟨q, ((mem_maximalProfiles_iff ps q).mp hq).1, covers_refl q⟩

def MaximalMatch {V E : Type} (ps qs : List (Profile V E)) : Prop :=
  (∀ p, Maximal ps p → ∃ q, Maximal qs q ∧ Covers p q ∧ Covers q p) ∧
  (∀ q, Maximal qs q → ∃ p, Maximal ps p ∧ Covers q p ∧ Covers p q)

private theorem maximal_match_forward {V E : Type} (ps qs : List (Profile V E))
    (h : MutualCover ps qs) (p : Profile V E) (hp : Maximal ps p) :
    ∃ q, Maximal qs q ∧ Covers p q ∧ Covers q p := by
  obtain ⟨q, hq, hpq⟩ := h.1 p hp.1
  obtain ⟨r, hr, hqr⟩ := h.2 q hq
  have hrp := hp.2 r hr (covers_trans hpq hqr)
  have hqp := covers_trans hqr hrp
  refine ⟨q, ⟨hq, ?_⟩, hpq, hqp⟩
  intro s hs hqs
  obtain ⟨r, hr, hsr⟩ := h.2 s hs
  have hrp := hp.2 r hr (covers_trans hpq (covers_trans hqs hsr))
  exact covers_trans hsr (covers_trans hrp hpq)

/-- Canonicality and lower bound: ANY exactly answer-preserving finite mask
representation must contain a matching maximal mask of each polarity; it
cannot replace that antichain with a strict subfamily (within this mask model). -/
theorem maximal_matching_iff {V E : Type} (ps qs : List (Profile V E)) :
    MutualCover ps qs ↔ MaximalMatch ps qs := by
  constructor
  · intro h
    exact ⟨maximal_match_forward ps qs h, maximal_match_forward qs ps ⟨h.2, h.1⟩⟩
  · intro h
    constructor
    · intro p hp
      obtain ⟨m, hm, hpm⟩ := maximal_above ps p hp
      obtain ⟨q, hq, hmq, _⟩ := h.1 m hm
      exact ⟨q, hq.1, covers_trans hpm hmq⟩
    · intro q hq
      obtain ⟨m, hm, hqm⟩ := maximal_above qs q hq
      obtain ⟨p, hp, hmp, _⟩ := h.2 m hm
      exact ⟨p, hp.1, covers_trans hqm hmp⟩

def goalSummary {V E : Type} [DecidableEq E] (ps : List (Profile V E))
    (q : V → Bool) : List (Profile Bool E) :=
  maximalProfiles (bucket q ps)

theorem goal_summary_exact {V E : Type} [DecidableEq E] (ps : List (Profile V E))
    (q : V → Bool) (K : List E) :
    answer ps q K = answer (goalSummary ps q) id K := by
  rw [answer_bucket_exact ps q K]
  exact four_verdict_transfer _ _ (maximalProfiles_cover _) id K

/-- Strong exactness statement: within polarity/evidence-mask representations,
matching maximal masks are necessary and sufficient for every four-valued answer. -/
theorem goal_maximal_iff {V E Q : Type} [DecidableEq E]
    (ps qs : List (Profile V E)) (query : Q → V → Bool) :
    (∀ q K, answer ps (query q) K = answer qs (query q) K) ↔
      ∀ q, MaximalMatch (bucket (query q) ps) (bucket (query q) qs) := by
  rw [goal_equivalence_iff]
  constructor
  · intro h q; exact (maximal_matching_iff _ _).mp (h q)
  · intro h q; exact (maximal_matching_iff _ _).mpr (h q)

/-- Information-theoretic coarsest equivalence, with arbitrary requested
future query/context pairs. No unrestricted compression or bit-optimal code
is claimed. This applies beyond the mask representation. -/
theorem exact_report_iff {S C R : Type} (observe : S → C) (respond : S → R → Verdict) :
    (∃ decode : C → R → Verdict, ∀ s r, decode (observe s) r = respond s r) ↔
      ∀ s t, observe s = observe t → ∀ r, respond s r = respond t r := by
  classical
  constructor
  · rintro ⟨decode, hd⟩ s t eq r
    rw [← hd s r, ← hd t r, eq]
  · intro sep
    let decode : C → R → Verdict := fun c r =>
      if h : ∃ s, observe s = c then respond (Classical.choose h) r else .inconsistent
    refine ⟨decode, ?_⟩
    intro s r
    have h : ∃ t, observe t = observe s := ⟨s, rfl⟩
    change (if h' : ∃ t, observe t = observe s then respond (Classical.choose h') r
      else .inconsistent) = respond s r
    rw [dif_pos h]
    exact sep _ _ (Classical.choose_spec h) r

/-- A report consisting of the FULL finite declared answer table is coarsest:
every exact report must distinguish every unequal table (not only today's answer). -/
def answerTable {S R : Type} (requests : List R) (respond : S → R → Verdict) (s : S) :
    List Verdict := requests.map (respond s)

theorem answer_table_iff {S C R : Type} (requests : List R) (observe : S → C)
    (respond : S → R → Verdict) (complete : ∀ r, r ∈ requests) :
    (∃ decode : C → R → Verdict, ∀ s r, decode (observe s) r = respond s r) ↔
      ∀ s t, observe s = observe t → answerTable requests respond s = answerTable requests respond t := by
  rw [exact_report_iff]
  constructor
  · intro h s t eq
    apply List.map_inj_left.mpr
    intro r _
    exact h s t eq r
  · intro h s t eq r
    exact (List.map_inj_left.mp (h s t eq)) r (complete r)

/-- Removing a maximal polarity mask without any equivalent replacement
from a subrepresentation loses that possibility at its own retention context. -/
theorem omit_maximal_changes_answer {E : Type} [DecidableEq E]
    (ps qs : List (Profile Bool E)) (p : Profile Bool E) (hp : Maximal ps p)
    (sub : ∀ q ∈ qs, q ∈ ps)
    (omitted : ∀ q ∈ qs, ¬ (Covers p q ∧ Covers q p)) :
    answer ps id p.accepted ≠ answer qs id p.accepted := by
  intro eq
  have heq := (verdict_exact_iff _ _ _ _).mp eq
  have hcan : Can ps p.value p.accepted := ⟨p, hp.1, rfl, fun _ h => h⟩
  have hnext : Can qs p.value p.accepted := by
    cases hv : p.value with
    | false =>
      have h := (possible_bucket_false ps p.accepted).mpr (by simpa [hv] using hcan)
      exact (possible_bucket_false qs p.accepted).mp (heq.2 ▸ h)
    | true =>
      have h := (possible_bucket_true ps p.accepted).mpr (by simpa [hv] using hcan)
      exact (possible_bucket_true qs p.accepted).mp (heq.1 ▸ h)
  obtain ⟨q, hq, hv, hc⟩ := hnext
  have cover : Covers p q := ⟨hv.symm, hc⟩
  exact omitted q hq ⟨cover, hp.2 q (sub q hq) cover⟩

/-- In a fixed ontology/evidence catalog, every declared request can be set
in one event; the next theorem also covers arbitrary finite event sequences
using the upstream FutureEq definition, including the initial response. -/
def requestMachine {V E Q : Type} [DecidableEq E] (query : Q → V → Bool) :
    Semantics (List (Profile V E) × (Q × List E)) (Q × List E) Verdict :=
  ⟨fun s request => (s.1, request),
    fun s => answer s.1 (query s.2.1) s.2.2⟩

theorem all_future_requests_iff {V E Q : Type} [DecidableEq E]
    (query : Q → V → Bool) (ps qs : List (Profile V E)) (r : Q × List E) :
    FutureEq (requestMachine query) (ps, r) (qs, r) ↔
      ∀ q, MaximalMatch (bucket (query q) ps) (bucket (query q) qs) := by
  -- The request context does not affect the underlying profile collection.
  constructor
  · intro h
    apply (goal_maximal_iff ps qs query).mp
    intro q K
    have eq := congrFun h [(q,K)]
    exact eq
  · intro h
    have exactAnswers := (goal_maximal_iff ps qs query).mpr h
    funext events
    induction events generalizing r with
    | nil => exact exactAnswers r.1 r.2
    | cons event rest ih => exact ih event

-- Nontrivial strictness: middle value can be erased for the two declared
-- thresholds, although retaining all possible values would forbid it.
def ends : List (Profile Int Unit) := [⟨0, []⟩, ⟨2, []⟩]
def middle : List (Profile Int Unit) := [⟨0, []⟩, ⟨1, []⟩, ⟨2, []⟩]

theorem middle_is_invisible_to_two_goals (rule : Rule) (K : List Unit) :
    answer ends (required rule) K = answer middle (required rule) K := by
  cases K with
  | nil => cases rule <;> decide
  | cons a tail =>
    cases a
    cases rule <;> rfl

theorem middle_is_not_candidate_equivalent :
    Can middle 1 [] ∧ ¬ Can ends 1 [] := by
  constructor
  · exact ⟨⟨1, []⟩, by simp [middle], rfl, by simp⟩
  · rintro ⟨p, hp, hv, _⟩
    simp [ends] at hp
    rcases hp with h | h <;> subst p <;> contradiction

#print axioms answer_bucket_exact
#print axioms bool_bucket_equivalence_iff
#print axioms goal_equivalence_iff
#print axioms finite_maximal_above
#print axioms maximal_above
#print axioms coversBool_iff
#print axioms mem_maximalProfiles_iff
#print axioms maximalProfiles_cover
#print axioms maximal_matching_iff
#print axioms goal_summary_exact
#print axioms goal_maximal_iff
#print axioms exact_report_iff
#print axioms answer_table_iff
#print axioms omit_maximal_changes_answer
#print axioms all_future_requests_iff
#print axioms middle_is_invisible_to_two_goals
#print axioms middle_is_not_candidate_equivalent

end OntologyAssurance
