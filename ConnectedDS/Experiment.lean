module

public import ConnectedDS.Projection
public import ConnectedDS.Sample

public section
open Filter Real Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

/-- A marked exterior family and one independent draw per mark. Only
the invariant of the common part, rather than the full response, is
included in the auxiliary index type. -/
structure Experiment (N : ℕ) where
  n : ℕ
  V : Type
  W : Type
  K : Type
  Ω : Type
  T : Type
  [fv : Fintype V]
  [fw : Fintype W]
  [fk : Fintype K]
  [fo : Fintype Ω]
  [no : Nonempty Ω]
  labels : (V ⊕ W) ≃ Fin N
  A : Finset (Marked V K)
  B : Finset (Marked V K)
  draw : Sample Ω
  attach : (K → Ω) → Marked W K
  index : (K → Ω) → T

attribute [instance] Experiment.fv Experiment.fw Experiment.fk Experiment.fo Experiment.no

namespace Experiment
variable {N : ℕ} (D : Experiment N)

@[expose] def kernel (v : D.K → D.Ω) :=
  (D.attach v).common (D.draw.subst v)

@[expose] def stage : Stage N where
  n := D.n
  V := D.V
  W := D.W
  K := D.K
  Ω := D.K → D.Ω
  Part := D.T
  ListType := Finset D.K → Polynomial ℤ
  EvalType := Polynomial ℤ
  labels := D.labels
  A := D.A
  B := D.B
  outcomes := Finset.univ
  parts := distinct Finset.univ D.index
  actual := D.index
  attachment := D.attach
  code := fun p => Marked.code (D.kernel (Function.invFun D.index p))
  evaluate := fun w => (D.draw.subst w).apply

/-- The recognition argument does not refer to coefficient lists or
losses. It must take an arbitrary competing simple graph as input. -/
structure Recognition : Prop where
  sub : D.B ⊆ D.A
  reps : Marked.Irredundant D.B
  gen : ∀ P ∈ D.B, P.Generating
  disjoint : ∀ w, (D.attach w).DisjointMarks
  connected : ∀ w, (D.attach w).graph.Connected
  marked : ∀ w k, ((D.attach w).sets k).Nonempty
  projected : ∀ w, (D.attach w).Projects (D.draw.subst w)
  invariant : ∀ v w, D.index v = D.index w →
    ∀ᶠ t in atTop, (D.kernel v).value t = (D.kernel w).value t
  recover : ∀ w, ∀ P ∈ D.B, ∀ H : SimpleGraph (D.V ⊕ D.W),
    spectrum H = spectrum (P.attach (D.attach w)) →
    ∃ Q ∈ D.A, Nonempty (Q.attach (D.attach w) ≃g H)

theorem conditions (h : D.Recognition) : D.stage.Conditions := by
  refine ⟨h.sub, h.reps, h.gen, (Finset.univ_nonempty : (Finset.univ : Finset (D.K → D.Ω)).Nonempty),
    fun w hw => mem_distinct.mpr ⟨w, hw, rfl⟩, fun w _ => h.connected w,
    fun w _ => h.marked w, ?_, ?_, fun w _ => h.recover w⟩
  · intro p _ P hp Q _ he
    exact Marked.identify_code (V := D.V) (K := D.K) (h.projected (Function.invFun D.index p)).vanishing
      (h.gen P hp) he
  · intro w _ P _ Q _ he
    let v := Function.invFun D.index (D.index w)
    have hi : D.index v = D.index w := Function.invFun_eq ⟨w, rfl⟩
    refine Marked.cancel_code (V := D.V) (W := D.W) (K := D.K) (H := D.kernel v) (z := D.draw.subst w) (h.disjoint w) ?_ he
    filter_upwards [h.invariant v w hi, (D.attach w).common_value (D.draw.subst w)]
      with t ht hv
    rw [ht]
    exact (eq_add_of_sub_eq hv.symm)

/-- Uniform numerical estimates needed from the three constructions. -/
structure Estimates (a b c u v : ℝ) : Prop where
  positive : 1 ≤ D.n
  small : D.n ≤ N
  gap : (N : ℝ) - D.n ≤ u * N / √(log N)
  core : (2 : ℝ) ^ ((D.n.choose 2 : ℝ) - v * D.n * log D.n ^ 3) ≤ D.B.card
  comparison : (D.A.card : ℝ) ≤ exp (a * N) * D.B.card
  few : ((distinct Finset.univ D.index).card : ℝ) ≤ exp (b * N)
  oneStep : ∃ d h ε, D.draw.Bound d h ∧ 0 ≤ ε ∧
    Fintype.card D.K * ε ≤ exp (-c * N * √(log N)) ∧
    Sample.Separates D.K D.draw (Fintype.card D.V) (Fintype.card D.W) d h ε

theorem bounds {a b c u v : ℝ} (h : D.Estimates a b c u v) :
    D.stage.Bounds a b c u v := by
  refine ⟨h.positive, h.small, h.gap, h.core, h.comparison, h.few, ?_⟩
  intro p _
  obtain ⟨d, h, ε, hd, he, hs, sep⟩ := h.oneStep
  let w := Function.invFun D.index p
  have hl := Sample.expected_loss hd he sep D.A (D.attach w) w
  refine hl.trans ?_
  change _ ≤ ((Finset.univ : Finset (D.K → D.Ω)).card : ℝ) *
    (exp (-c * N * √(log N)) * D.A.card)
  rw [Finset.card_univ]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

end Experiment

/-- The final reduction for an independent product of substitution
laws. The hypotheses no longer mention the multiaffine list test. -/
theorem lower_bound_of_experiments {a b c u v : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hex : ∀ᶠ N : ℕ in atTop, ∃ D : Experiment N, D.Recognition ∧ D.Estimates a b c u v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ ((N.choose 2 : ℝ) - C * (N : ℝ)^2 / √(log N)) ≤ (connectedCount N : ℝ) := by
  apply lower_bound_of_stages (a := a) (b := b) hc hu hv
  filter_upwards [hex] with N h
  obtain ⟨D, hr, he⟩ := h
  exact ⟨D.stage, D.conditions hr, D.bounds he⟩

end ConnectedDS
