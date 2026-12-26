module

public import ConnectedDS.Marked
public import ConnectedDS.ChooseAttachment
import Mathlib.Tactic.Positivity

public section
open scoped Classical
open Real Filter
namespace ConnectedDS

/-- Data at one final order. A and B use representatives of marked classes.
The common resolvent part may depend on the sampled attachment. -/
structure Stage (N : ℕ) where
  n : ℕ
  V : Type
  W : Type
  K : Type
  Ω : Type
  Part : Type
  ListType : Type
  EvalType : Type
  [fv : Fintype V]
  [fw : Fintype W]
  labels : (V ⊕ W) ≃ Fin N
  A : Finset (Marked V K)
  B : Finset (Marked V K)
  outcomes : Finset Ω
  parts : Finset Part
  actual : Ω → Part
  attachment : Ω → Marked W K
  code : Part → Marked V K → ListType
  evaluate : Ω → ListType → EvalType

attribute [instance] Stage.fv Stage.fw

namespace Stage
variable {N : ℕ} (d : Stage N)

/-- Uniform bounds supplied by the core count, choice of sizes and
construction of the attachment. -/
structure Bounds (a b c u v : ℝ) : Prop where
  positive : 1 ≤ d.n
  small : d.n ≤ N
  gap : (N : ℝ) - d.n ≤ u * N / √(log N)
  core : (2 : ℝ) ^ ((d.n.choose 2 : ℝ) - v * d.n * log d.n ^ 3) ≤ d.B.card
  comparison : (d.A.card : ℝ) ≤ exp (a * N) * d.B.card
  few : (d.parts.card : ℝ) ≤ exp (b * N)
  separated : ∀ p ∈ d.parts,
    ∑ w ∈ d.outcomes, (loss (d.A.image (d.code p)) (d.evaluate w) : ℝ) ≤
      d.outcomes.card * (exp (-c * N * √(log N)) * d.A.card)

/-- Graph-theoretic and algebraic inputs to the final argument.
Recovery only has to locate a competitor within the comparison family,
with no uniqueness requirement. -/
structure Conditions : Prop where
  sub : d.B ⊆ d.A
  reps : Marked.Irredundant d.B
  gen : ∀ X ∈ d.B, X.Generating
  sample : d.outcomes.Nonempty
  parts : ∀ w ∈ d.outcomes, d.actual w ∈ d.parts
  connected : ∀ w ∈ d.outcomes, (d.attachment w).graph.Connected
  marked : ∀ w ∈ d.outcomes, ∀ k, ((d.attachment w).sets k).Nonempty
  identify : ∀ p ∈ d.parts, ∀ X ∈ d.B, ∀ Y ∈ d.A,
    d.code p X = d.code p Y → X.Same Y
  cancel : ∀ w ∈ d.outcomes, ∀ X ∈ d.B, ∀ Y ∈ d.A,
    spectrum (X.attach (d.attachment w)) = spectrum (Y.attach (d.attachment w)) →
    d.evaluate w (d.code (d.actual w) X) = d.evaluate w (d.code (d.actual w) Y)
  recover : ∀ w ∈ d.outcomes, ∀ X ∈ d.B, ∀ H : SimpleGraph (d.V ⊕ d.W),
    spectrum H = spectrum (X.attach (d.attachment w)) →
    ∃ Y ∈ d.A, Nonempty (Y.attach (d.attachment w) ≃g H)

/-- Labellings do not enter any of the separation tests. -/
@[expose] def labelled (w : d.Ω) (X : Marked d.V d.K) : SimpleGraph (Fin N) :=
  (X.attach (d.attachment w)).map d.labels

theorem labelled_poly (w : d.Ω) (X : Marked d.V d.K) :
    adjPoly (d.labelled w X) = spectrum (X.attach (d.attachment w)) :=
  adjPoly_map d.labels _

theorem labelled_connected (h : d.Conditions) {w : d.Ω} (hw : w ∈ d.outcomes)
    {X : Marked d.V d.K} (hx : X ∈ d.B) : (d.labelled w X).Connected :=
  (SimpleGraph.Iso.map d.labels _).connected_iff.mp
    ((h.gen _ hx).attach_connected (h.connected _ hw) (h.marked _ hw))

/-- For a surviving input, cancellation and list identification determine
its exterior among *all* comparison inputs. -/
theorem exterior (h : d.Conditions) {w : d.Ω} (hw : w ∈ d.outcomes)
    {X : Marked d.V d.K} (hx : X ∈ d.B)
    (hu : ∀ Y ∈ d.A, d.evaluate w (d.code (d.actual w) Y) =
      d.evaluate w (d.code (d.actual w) X) → d.code (d.actual w) Y = d.code (d.actual w) X)
    {Y : Marked d.V d.K} (hy : Y ∈ d.A)
    (he : spectrum (X.attach (d.attachment w)) = spectrum (Y.attach (d.attachment w))) :
    X.Same Y :=
  h.identify _ (h.parts w hw) _ hx _ hy (hu _ hy (h.cancel w hw _ hx _ hy he).symm).symm

theorem labelled_ds (h : d.Conditions) {w : d.Ω} (hw : w ∈ d.outcomes)
    {X : Marked d.V d.K} (hx : X ∈ d.B)
    (hu : ∀ Y ∈ d.A, d.evaluate w (d.code (d.actual w) Y) =
      d.evaluate w (d.code (d.actual w) X) → d.code (d.actual w) Y = d.code (d.actual w) X) :
    IsDS (d.labelled w X) := by
  intro H hH
  let H' := H.comap d.labels
  let e : H' ≃g H := SimpleGraph.Iso.comap d.labels H
  have he : spectrum H' = spectrum (X.attach (d.attachment w)) :=
    (spectrum_iso e).trans (hH.trans (d.labelled_poly w X))
  obtain ⟨Y, hy, ⟨f⟩⟩ := h.recover _ hw _ hx H' he
  have hsame := d.exterior h hw hx hu hy (he.symm.trans (spectrum_iso f).symm)
  obtain ⟨g⟩ := hsame.attach_iso (Marked.Same.refl (d.attachment w))
  exact ⟨(SimpleGraph.Iso.map d.labels _).symm.trans (g.trans (f.trans e))⟩

/-- The final use of the separation argument. Take the sum of the
bounds over possible common parts, then use only the actual one. -/
theorem survivors {a b c u v : ℝ} (h : d.Conditions) (bounds : d.Bounds a b c u v)
    (budget : 4 * (d.parts.card * (exp (-c * N * √(log N)) * d.A.card)) ≤ d.B.card) :
    ∃ k : ℕ, ∃ F : Fin k → SimpleGraph (Fin N), d.B.card ≤ 2 * k ∧
      (∀ i, (F i).Connected) ∧ (∀ i, IsDS (F i)) ∧
      Function.Injective (fun i => adjPoly (F i)) := by
  have hi : ∀ p ∈ d.parts, Set.InjOn (d.code p) d.B := by
    intro p hp X hx Y hy he
    exact h.reps _ hx _ hy (h.identify _ hp _ hx _ (h.sub hy) he)
  obtain ⟨w, hw, S, hs, half, unique⟩ := choose_attachment d.A d.B h.sub d.parts
    d.outcomes h.sample d.actual h.parts d.code d.evaluate hi _ bounds.separated budget
  have hd : ∀ X ∈ S, IsDS (d.labelled w X) :=
    fun X hx => d.labelled_ds h hw (hs hx) (unique X hx)
  have hc : ∀ X ∈ S, (d.labelled w X).Connected :=
    fun _ hx => d.labelled_connected h hw (hs hx)
  have sep : ∀ X ∈ S, ∀ Y ∈ S, adjPoly (d.labelled w X) = adjPoly (d.labelled w Y) → X = Y := by
    intro X hx Y hy he
    rw [labelled_poly, labelled_poly] at he
    exact h.reps _ (hs hx) _ (hs hy)
      (d.exterior h hw (hs hx) (unique X hx) (h.sub (hs hy)) he)
  obtain ⟨F, h1, h2, h3⟩ := index_survivors S _ hc hd sep
  exact ⟨S.card, F, half, h1, h2, h3⟩

end Stage

/-- Count the survivors given a stage at each sufficiently large order.
`Experiment` supplies the stages and `Scheme.trials` constructs the experiments. -/
theorem lower_bound_of_stages {a b c u v : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (stages : ∀ᶠ N : ℕ in atTop, ∃ d : Stage N, d.Conditions ∧ d.Bounds a b c u v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (2 : ℝ) ^ ((N.choose 2 : ℝ) - C * (N : ℝ)^2 / √(log N)) ≤ (connectedCount N : ℝ) := by
  apply lower_bound_of_families hu hv
  filter_upwards [stages, eventual_selection_budget a b c hc] with N h he
  obtain ⟨d, hd, hb⟩ := h
  have budget := he _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hb.comparison hb.few
  obtain ⟨k, F, hk, hF⟩ := d.survivors hd hb budget
  exact ⟨d.n, d.B.card, k, F, hb.positive, hb.small, hb.gap, hb.core, hk, hF⟩

end ConnectedDS
