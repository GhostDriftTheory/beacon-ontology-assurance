import GoalMinimal

/-!
End-to-end, scoped source-to-assurance proof. The receiver recomputes a
goal-minimal summary of the actual typed OWL context. Physical coverage and
realization are explicit independent contracts; no desired numerical verdict
is assumed. The fixture in OntologyFixture proves the contracts.
-/
namespace OntologyAssurance.LifecycleBridge
open BeaconFiniteClosure
open ResponsibilityOS.Lineage
open OWL

/-- Full typed binding, not a name/hash standing in for ontology semantics.
Evidence identities are positions in the declared immutable fact catalogue;
any content/order change makes a new typed context.
Physical implementation identity, authority and authenticity must be verified externally. -/
structure Context (h n : Nat) where
  binding : Lifecycle.Binding
  time : Fin h
  rule : Rule
  tbox : List (OWL.Axiom n)
  left : Fin n
  right : Fin n
  facts : List (Expr n)
  live : List Nat
  deriving DecidableEq, Repr

def ruleName : Rule → String
  | .wide => "wide"
  | .strict => "strict"

def Context.catalog {h n : Nat} (s : Context h n) : List Nat := List.range s.facts.length

def Context.valid {h n : Nat} (s : Context h n) : Bool :=
  decide (s.binding.rule = ruleName s.rule) &&
    s.live.all (fun i => decide (i < s.facts.length))

theorem valid_within {h n : Nat} (s : Context h n) (hv : s.valid = true) :
    ∀ e ∈ s.live, e ∈ s.catalog := by
  have hh : s.binding.rule = ruleName s.rule ∧ ∀ e ∈ s.live, e < s.facts.length := by
    simpa [Context.valid, List.all_eq_true] using hv
  intro e he
  exact List.mem_range.mpr (hh.2 e he)

def Context.score {h n : Nat} (s : Context h n) (a : Assignment n) : Int :=
  bitCount (a s.left) (a s.right)

def Context.accepts {h n : Nat} (s : Context h n) (e : Nat) (a : Assignment n) : Bool :=
  match s.facts[e]? with
  | some expr => expr.eval a
  | none => false

def Context.modelAccepts {h n : Nat} {D : Type} (s : Context h n)
    (e : Nat) (I : Interpretation n D) : Prop :=
  match s.facts[e]? with
  | some expr => expr.holds I I.window
  | none => False

theorem model_accepts_exact {h n : Nat} {D : Type} (s : Context h n) (e : Nat)
    (I : Interpretation n D) :
    s.accepts e (assignmentAt I I.window) = true ↔ s.modelAccepts e I := by
  unfold Context.accepts Context.modelAccepts
  cases s.facts[e]? with
  | none => simp
  | some expr => exact expr_eval_exact I I.window expr

def Context.profiles {h n : Nat} (s : Context h n) : List (Profile Int Nat) :=
  (models s.tbox).map (compileProfile s.catalog s.score s.accepts)

def Context.summary {h n : Nat} (s : Context h n) : List (Profile Bool Nat) :=
  goalSummary s.profiles (required s.rule)

def Context.verdictAt {h n : Nat} (s : Context h n) (K : List Nat) : Verdict :=
  answer s.summary id K

theorem summary_owl_exact {h n : Nat} (s : Context h n) (K : List Nat)
    (within : ∀ e ∈ K, e ∈ s.catalog) (v : Int) :
    Can s.profiles v K ↔ ∃ (D : Type) (I : Interpretation n D),
      Satisfies I s.tbox ∧ s.score (assignmentAt I I.window) = v ∧
        ∀ e ∈ K, s.modelAccepts e I := by
  rw [Context.profiles, compiled_candidate_exact _ _ _ _ _ _ within]
  constructor
  · rintro ⟨a, ha, hv, he⟩
    obtain ⟨D, I, hT, hI⟩ := (owl_model_projection_exact s.tbox a).mp ha
    refine ⟨D, I, hT, by rw [hI]; exact hv, ?_⟩
    intro e hk
    apply (model_accepts_exact s e I).mp
    rw [hI]
    exact he e hk
  · rintro ⟨D, I, hT, hv, he⟩
    exact ⟨assignmentAt I I.window, (owl_model_projection_exact _ _).mpr ⟨D,I,hT,rfl⟩,
      hv, fun e hk => (model_accepts_exact s e I).mpr (he e hk)⟩

/-- A physical model is specified independently of the finite OWL model list.
Each allowed physical world is covered, each finite local model is realized,
and both the measured count and each evidence assertion agree on the relation.
These are modelling obligations, not assumed assurance conclusions. -/
structure Grounding {h n : Nat} (s : Context h n) (W : Type) where
  trajectory : W → Lifecycle.CyberWorld h
  admitted : W → Prop
  observation : Nat → W → Bool
  relates : W → Assignment n → Prop
  cover : ∀ w, admitted w → ∃ a ∈ models s.tbox, relates w a
  realize : ∀ a ∈ models s.tbox, ∃ w, admitted w ∧ relates w a
  scoreExact : ∀ w a, admitted w → relates w a → s.score a = (trajectory w).c s.time.val
  evidenceExact : ∀ w a, admitted w → relates w a → ∀ e ∈ s.catalog,
    s.accepts e a = observation e w

def Compatible {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (w : W) : Prop :=
  g.admitted w ∧ ∀ e ∈ K, g.observation e w = true

def Claim {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (w : W) : Prop :=
  numericClaim s.rule s.time.val (g.trajectory w)

/-- No physical-world underapproximation: both directions are proved from
coverage/realization and local evidence correspondence, not a list of sampled trajectories. -/
theorem compiled_physical_exact {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog) (v : Int) :
    Can s.profiles v K ↔ ∃ w, Compatible g K w ∧ (g.trajectory w).c s.time.val = v := by
  rw [Context.profiles, compiled_candidate_exact _ _ _ _ _ _ within]
  constructor
  · rintro ⟨a, ha, hv, he⟩
    obtain ⟨w, hw, hr⟩ := g.realize a ha
    refine ⟨w, ⟨hw, ?_⟩, (g.scoreExact w a hw hr).symm.trans hv⟩
    intro e hk
    rw [← g.evidenceExact w a hw hr e (within e hk)]
    exact he e hk
  · rintro ⟨w, ⟨hw, he⟩, hv⟩
    obtain ⟨a, ha, hr⟩ := g.cover w hw
    refine ⟨a, ha, (g.scoreExact w a hw hr).trans hv, ?_⟩
    intro e hk
    rw [g.evidenceExact w a hw hr e (within e hk)]
    exact he e hk

def HasGood {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) : Prop := ∃ w, Compatible g K w ∧ Claim g w

def HasBad {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) : Prop := ∃ w, Compatible g K w ∧ ¬ Claim g w

private theorem physical_good_raw {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog) :
    goodPossible s.profiles profileAccept (fun p => required s.rule p.value) K = true ↔
      HasGood g K := by
  rw [good_possible_iff]
  constructor
  · rintro ⟨v, hv, hq⟩
    obtain ⟨w, hw, he⟩ := (compiled_physical_exact g K within v).mp hv
    exact ⟨w, hw, (beacon_goal_exact s.rule s.time.val s.time.isLt
      (g.trajectory w) v he.symm).mp hq⟩
  · rintro ⟨w, hw, hc⟩
    let v := (g.trajectory w).c s.time.val
    exact ⟨v, (compiled_physical_exact g K within v).mpr ⟨w,hw,rfl⟩,
      (beacon_goal_exact s.rule s.time.val s.time.isLt (g.trajectory w) v rfl).mpr hc⟩

private theorem physical_bad_raw {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog) :
    badPossible s.profiles profileAccept (fun p => required s.rule p.value) K = true ↔
      HasBad g K := by
  change goodPossible s.profiles profileAccept (fun p => !(required s.rule p.value)) K = true ↔ _
  rw [good_possible_iff s.profiles (fun v => !(required s.rule v)) K]
  constructor
  · rintro ⟨v, hv, hq⟩
    obtain ⟨w, hw, he⟩ := (compiled_physical_exact g K within v).mp hv
    have eq := beacon_goal_exact s.rule s.time.val s.time.isLt (g.trajectory w) v he.symm
    refine ⟨w, hw, ?_⟩
    intro hc
    have htrue := eq.mpr hc
    simp [htrue] at hq
  · rintro ⟨w, hw, hc⟩
    let v := (g.trajectory w).c s.time.val
    refine ⟨v, (compiled_physical_exact g K within v).mpr ⟨w,hw,rfl⟩, ?_⟩
    have eq := beacon_goal_exact s.rule s.time.val s.time.isLt (g.trajectory w) v rfl
    cases hq : required s.rule v with
    | false => rfl
    | true => exact False.elim (hc (eq.mp hq))

/-- The executable compressed interface has EXACT good and bad physical
witness semantics for every valid retained-evidence context. -/
theorem physical_summary_exact {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog) :
    (goodPossible s.summary profileAccept (fun p => p.value) K = true ↔ HasGood g K) ∧
    (badPossible s.summary profileAccept (fun p => p.value) K = true ↔ HasBad g K) := by
  have eq := (verdict_exact_iff _ _ _ _).mp (goal_summary_exact s.profiles (required s.rule) K)
  change (goodPossible (goalSummary s.profiles (required s.rule)) profileAccept (fun p => id p.value) K = true ↔ HasGood g K) ∧
    (badPossible (goalSummary s.profiles (required s.rule)) profileAccept (fun p => id p.value) K = true ↔ HasBad g K)
  exact ⟨by rw [← eq.1]; exact physical_good_raw g K within,
    by rw [← eq.2]; exact physical_bad_raw g K within⟩

def Meaning {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) : Verdict → Prop
  | .pass => HasGood g K ∧ ¬ HasBad g K
  | .fail => ¬ HasGood g K ∧ HasBad g K
  | .hold => HasGood g K ∧ HasBad g K
  | .inconsistent => ¬ HasGood g K ∧ ¬ HasBad g K

/-- All four results exact, not just PASS safety. HOLD carries both kinds of
witness; INCONSISTENT is absence of both, not an empty universal proof. -/
theorem four_physical_verdicts_exact {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog) (v : Verdict) :
    s.verdictAt K = v ↔ Meaning g K v := by
  have hh := physical_summary_exact g K within
  unfold Context.verdictAt answer review
  cases hg : goodPossible s.summary profileAccept (fun p => p.value) K <;>
    cases hb : badPossible s.summary profileAccept (fun p => p.value) K <;>
    cases v <;> simp_all [Meaning, fromPossibility]

theorem pass_physical_nonvacuous {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog)
    (passed : s.verdictAt K = .pass) :
    (∃ w, Compatible g K w) ∧ ∀ w, Compatible g K w → Claim g w := by
  classical
  obtain ⟨⟨w, hw, _⟩, noBad⟩ := (four_physical_verdicts_exact g K within .pass).mp passed
  refine ⟨⟨w, hw⟩, ?_⟩
  intro x hx
  exact Classical.byContradiction (fun bad => noBad ⟨x, hx, bad⟩)

theorem fail_physical_nonvacuous {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog)
    (failed : s.verdictAt K = .fail) :
    (∃ w, Compatible g K w) ∧ ∀ w, Compatible g K w → ¬ Claim g w := by
  obtain ⟨noGood, ⟨w, hw, _⟩⟩ := (four_physical_verdicts_exact g K within .fail).mp failed
  exact ⟨⟨w, hw⟩, fun x hx hc => noGood ⟨x, hx, hc⟩⟩

theorem inconsistent_no_physical_world {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog)
    (inc : s.verdictAt K = .inconsistent) : ¬ ∃ w, Compatible g K w := by
  classical
  obtain ⟨noGood, noBad⟩ := (four_physical_verdicts_exact g K within .inconsistent).mp inc
  rintro ⟨w, hw⟩
  by_cases hc : Claim g w
  · exact noGood ⟨w, hw, hc⟩
  · exact noBad ⟨w, hw, hc⟩

/-- At a fixed grounded context, withdrawal only enlarges the compatible
world set; positive and negative witnesses cannot silently disappear. -/
theorem withdrawal_witnesses {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K smaller : List Nat) (sub : ∀ e ∈ smaller, e ∈ K) :
    (HasGood g K → HasGood g smaller) ∧ (HasBad g K → HasBad g smaller) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨had, he⟩, good⟩
    exact ⟨w, ⟨had, fun e hem => he e (sub e hem)⟩, good⟩
  · rintro ⟨w, ⟨had, he⟩, bad⟩
    exact ⟨w, ⟨had, fun e hem => he e (sub e hem)⟩, bad⟩

theorem withdrawal_verdicts {h n : Nat} {s : Context h n} {W : Type}
    (g : Grounding s W) (K smaller : List Nat) (within : ∀ e ∈ K, e ∈ s.catalog)
    (sub : ∀ e ∈ smaller, e ∈ K) :
    (s.verdictAt K = .pass → s.verdictAt smaller = .pass ∨ s.verdictAt smaller = .hold) ∧
    (s.verdictAt K = .fail → s.verdictAt smaller = .fail ∨ s.verdictAt smaller = .hold) ∧
    (s.verdictAt K = .hold → s.verdictAt smaller = .hold) := by
  classical
  have ws := withdrawal_witnesses g K smaller sub
  have within' : ∀ e ∈ smaller, e ∈ s.catalog := fun e he => within e (sub e he)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have good := ws.1 ((four_physical_verdicts_exact g K within .pass).mp v).1
    by_cases bad : HasBad g smaller
    · exact Or.inr ((four_physical_verdicts_exact g smaller within' .hold).mpr ⟨good,bad⟩)
    · exact Or.inl ((four_physical_verdicts_exact g smaller within' .pass).mpr ⟨good,bad⟩)
  · intro v
    have bad := ws.2 ((four_physical_verdicts_exact g K within .fail).mp v).2
    by_cases good : HasGood g smaller
    · exact Or.inr ((four_physical_verdicts_exact g smaller within' .hold).mpr ⟨good,bad⟩)
    · exact Or.inl ((four_physical_verdicts_exact g smaller within' .fail).mpr ⟨good,bad⟩)
  · intro v
    obtain ⟨good,bad⟩ := (four_physical_verdicts_exact g K within .hold).mp v
    exact (four_physical_verdicts_exact g smaller within' .hold).mpr ⟨ws.1 good,ws.2 bad⟩

/-- Packet uses content equality for the entire typed snapshot. A stale
packet is rejected even if the numerical verdict did not change. -/
structure Packet (h n : Nat) where
  context : Context h n
  verdict : Verdict
  deriving DecidableEq, Repr

def issue {h n : Nat} (s : Context h n) : Option (Packet h n) :=
  if s.valid then some ⟨s, s.verdictAt s.live⟩ else none

def verify {h n : Nat} (s : Context h n) (p : Packet h n) : Bool :=
  decide (issue s = some p)

theorem verified_exact {h n : Nat} (s : Context h n) (p : Packet h n) :
    verify s p = true ↔ s.valid = true ∧ p.context = s ∧ p.verdict = s.verdictAt s.live := by
  rcases p with ⟨ctx, v⟩
  cases hv : s.valid with
  | false => simp [verify, issue, hv]
  | true =>
    simp only [verify, issue, hv, Bool.true_eq, if_true, decide_eq_true_eq, Option.some.injEq, Packet.mk.injEq, true_and]
    exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩, fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem stale_packet_rejected {h n : Nat} (s : Context h n) (p : Packet h n)
    (changed : p.context ≠ s) : verify s p = false :=
  Bool.eq_false_iff.mpr (fun ok => changed ((verified_exact s p).mp ok).2.1)

theorem invalid_packet_rejected {h n : Nat} (s : Context h n) (p : Packet h n)
    (bad : s.valid = false) : verify s p = false := by
  simp [verify, issue, bad]

/-- Each external credential is wrapped in the exact ontology context. Old
credentials with equal legacy binding but different typed content are filtered out.
The receiver (not the wire packet) supplies these trusted records. -/
structure BoundCredential (h n : Nat) where
  context : Context h n
  credential : Lifecycle.Credential

def currentGates {h n : Nat} (s : Context h n) (records : List (BoundCredential h n)) :
    Lifecycle.GateRecords :=
  ⟨s.binding, (records.filter (fun r => decide (r.context = s))).map BoundCredential.credential⟩

theorem typed_gate_sound {h n : Nat} (s : Context h n) (records : List (BoundCredential h n))
    (ready : Lifecycle.ready (currentGates s records)) :
    ∀ k : Lifecycle.CredentialKind, ∃ r ∈ records, r.context = s ∧
      r.credential.kind = k ∧ r.credential.binding = s.binding ∧
      r.credential.live = true ∧ r.credential.trusted = true ∧ r.credential.asserted = true := by
  intro k
  obtain ⟨c, hc, hk, hbinding, hLive, hTrust, hAssert⟩ := ready k
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp hc
  obtain ⟨hm, hctx⟩ := List.mem_filter.mp hr
  exact ⟨r, hm, of_decide_eq_true hctx, eq ▸ hk, eq ▸ hbinding,
    eq ▸ hLive, eq ▸ hTrust, eq ▸ hAssert⟩

/-- A single accepted boundary, with its future history. -/
def BoundarySound {h n : Nat} {W : Type}
    (s : Context h n) (g : Grounding s W) (packet : Packet h n)
    (raw last : Epoch) (same : s.binding.generation = raw.generation)
    (policy : Policy) (records : List (BoundCredential h n))
    (history : History policy (Lifecycle.enroll raw (Lifecycle.dutyFor s.binding) same packet.verdict) last) : Prop :=
    packet.context = s ∧
    Meaning g s.live packet.verdict ∧
    (packet.verdict = .pass → (∃ w, Compatible g s.live w) ∧
      ∀ w, Compatible g s.live w → Claim g w) ∧
    (packet.verdict ≠ .pass → ∃ endpoint,
      Follows history (.openDuty (Lifecycle.dutyFor s.binding)) endpoint ∧ Sound policy last endpoint) ∧
    (∀ e ∈ raw.duties, ∃ endpoint, Follows history (.openDuty e) endpoint ∧ Sound policy last endpoint) ∧
    (Lifecycle.finalizable packet.verdict
      (Lifecycle.enroll raw (Lifecycle.dutyFor s.binding) same packet.verdict) (currentGates s records) →
      (∃ w, Compatible g s.live w) ∧ (∀ w, Compatible g s.live w → Claim g w) ∧ raw.duties = [] ∧
      (∀ k : Lifecycle.CredentialKind, ∃ r ∈ records, r.context = s ∧
        r.credential.kind = k ∧ r.credential.binding = s.binding ∧
        r.credential.live = true ∧ r.credential.trusted = true ∧ r.credential.asserted = true))

/-- The single checked receiver theorem. The same accepted result means
exact physical witnesses; failure generates a duty; old/new duties reach
sound endpoints; finalization also requires independent exact-bound gates.
The history starts at the epoch after enrollment. -/
theorem ontology_end_to_end {h n : Nat} {W : Type}
    (s : Context h n) (g : Grounding s W) (packet : Packet h n)
    (verified : verify s packet = true)
    (raw last : Epoch) (same : s.binding.generation = raw.generation)
    (policy : Policy) (records : List (BoundCredential h n))
    (history : History policy (Lifecycle.enroll raw (Lifecycle.dutyFor s.binding) same packet.verdict) last) :
    BoundarySound s g packet raw last same policy records history := by
  unfold BoundarySound
  obtain ⟨valid, hcontext, hVerdict⟩ := (verified_exact s packet).mp verified
  have within := valid_within s valid
  have meaning := (four_physical_verdicts_exact g s.live within packet.verdict).mp hVerdict.symm
  have passed (hp : packet.verdict = .pass) :=
    pass_physical_nonvacuous g s.live within (hVerdict.symm.trans hp)
  refine ⟨hcontext, meaning, passed, ?_, ?_, ?_⟩
  · intro bad
    exact history_has_endpoint history (Lifecycle.new_duty raw _ same _ bad)
  · intro e he
    exact history_has_endpoint history (Lifecycle.old_preserved raw _ same _ e he)
  · rintro ⟨ok, empty, gates⟩
    obtain ⟨w, claim⟩ := passed ok
    exact ⟨w, claim, by simpa [Lifecycle.enroll, ok] using empty,
      typed_gate_sound s records gates⟩

/-- Arbitrarily many re-checked ontology/evidence/rule changes of the same
typed arity. Each boundary includes a fresh independently grounded context,
and each step must account for every previous duty. -/
inductive CheckedRun (h n : Nat) (W : Type) (policy : Policy) (origin : String) :
    Epoch → Epoch → Type where
  | done {e : Epoch} : CheckedRun h n W policy origin e e
  | next {old raw last : Epoch} (s : Context h n) (g : Grounding s W)
      (packet : Packet h n) (verified : verify s packet = true)
      (same : s.binding.generation = raw.generation)
      (originOK : s.binding.origin = origin)
      (records : List (BoundCredential h n))
      (advance : Step policy old (Lifecycle.enroll raw (Lifecycle.dutyFor s.binding) same packet.verdict))
      (tail : CheckedRun h n W policy origin
        (Lifecycle.enroll raw (Lifecycle.dutyFor s.binding) same packet.verdict) last) :
      CheckedRun h n W policy origin old last

def CheckedRun.toHistory {h n : Nat} {W : Type} {p : Policy} {o : String}
    {first last : Epoch} (r : CheckedRun h n W p o first last) : History p first last :=
  match r with
  | .done => .done
  | .next _ _ _ _ _ _ _ step tail => .next step tail.toHistory

def CheckedRun.EveryBoundarySound {h n : Nat} {W : Type} {p : Policy} {o : String}
    {first last : Epoch} (r : CheckedRun h n W p o first last) : Prop :=
  match r with
  | .done => True
  | @CheckedRun.next _ _ _ _ _ _ raw last s g packet _ same _ records _ tail =>
    s.binding.origin = o ∧
      BoundarySound s g packet raw last same p records tail.toHistory ∧ tail.EveryBoundarySound

theorem every_boundary_sound {h n : Nat} {W : Type} {p : Policy} {o : String}
    {first last : Epoch} (r : CheckedRun h n W p o first last) : r.EveryBoundarySound := by
  induction r with
  | done => trivial
  | next s g packet verified same originOK records advance tail ih =>
    exact ⟨originOK, ontology_end_to_end s g packet verified _ _ same p records tail.toHistory, ih⟩

theorem run_end_to_end {h n : Nat} {W : Type} {p : Policy} {o : String}
    {first last : Epoch} (r : CheckedRun h n W p o first last) :
    r.EveryBoundarySound ∧ ∀ d ∈ first.duties, ∃ endpoint,
      Follows r.toHistory (.openDuty d) endpoint ∧ Sound p last endpoint :=
  ⟨every_boundary_sound r, fun _ hd => history_has_endpoint r.toHistory hd⟩

/-- If the policy authorizes no closure, no responsibility can disappear
even if subsequent model changes restore PASS. -/
theorem no_close_no_disappearance {p : Policy} {first last : Epoch}
    (hh : History p first last) (noClose : ∀ token d gen, ¬ p.close token d gen)
    (d : Duty) (hd : d ∈ first.duties) :
    ∃ successor ∈ last.duties, Follows hh (.openDuty d) (.openDuty successor) := by
  obtain ⟨endpoint, path, sound⟩ := history_has_endpoint hh (x := .openDuty d) hd
  cases endpoint with
  | openDuty successor => exact ⟨successor, sound, path⟩
  | closed source gen token => exact False.elim (noClose token source gen sound.1)

#print axioms withdrawal_witnesses
#print axioms withdrawal_verdicts
#print axioms every_boundary_sound
#print axioms run_end_to_end
#print axioms no_close_no_disappearance

#print axioms valid_within
#print axioms model_accepts_exact
#print axioms summary_owl_exact
#print axioms compiled_physical_exact
#print axioms physical_summary_exact
#print axioms four_physical_verdicts_exact
#print axioms pass_physical_nonvacuous
#print axioms fail_physical_nonvacuous
#print axioms inconsistent_no_physical_world
#print axioms verified_exact
#print axioms stale_packet_rejected
#print axioms invalid_packet_rejected
#print axioms typed_gate_sound
#print axioms ontology_end_to_end

end OntologyAssurance.LifecycleBridge
