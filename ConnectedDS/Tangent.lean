module

public import ConnectedDS.GridPolynomials

public section
open Module
noncomputable section
namespace ConnectedDS
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- At a chosen point x take all polynomial rows giving relations on
the current set S. This also supplies difference quotients for the
separating determinant. -/
@[expose] def RelationRow (S : Finset V) (d : ℕ) (x : V) (B : V → Dual ℚ V) : Prop :=
  (∀ v, Low d (fun y => B y v)) ∧ (∀ y ∈ S, B y (y - x) = 0)

/-- The directions annihilated by every such row at x. -/
@[expose] def tangent (S : Finset V) (d : ℕ) (x : V) : Submodule ℚ V where
  carrier := {v | ∀ B, RelationRow S d x B → B x v = 0}
  zero_mem' := fun B _ => map_zero (B x)
  add_mem' := fun hu hv B h => by rw [map_add, hu B h, hv B h, add_zero]
  smul_mem' := fun r v hv B h => by rw [map_smul, hv B h, smul_zero]

theorem tangent_derivative {S : Finset V} {d e : ℕ} {x v : V}
    {f : W → ℚ} {g : W → Dual ℚ W}
    (L : V →ₗ[ℚ] W) (hx : x ∈ S) (hv : v ∈ tangent S d x)
    (hd : e ≤ d) (hf : Differential e f g) (hz : ∀ y ∈ S, f (L y) = 0) :
    g (L x) (L v) = 0 := by
  obtain ⟨B, hb, he, hl⟩ := hf.slope (L x)
  rw [← hb]
  apply hv (fun y => (B (L y)).comp L)
  refine ⟨fun w => ((hl (L w)).pull L).mono hd, ?_⟩
  intro y hy
  change B (L y) (L (y - x)) = 0
  rw [map_sub, ← he, hz y hy, hz x hx, sub_self]

/-- If one projection is onto on all the tangent spaces, a projected
polynomial of the allowed degree cannot vanish at all samples unless it
is identically zero. Use the univariate derivative on each line. -/
theorem projected_zero {S : Finset V} {d e : ℕ} {f : W → ℚ}
    (hs : S.Nonempty) (L : V →ₗ[ℚ] W)
    (hL : ∀ x ∈ S, ∀ w, ∃ v ∈ tangent S d x, L v = w)
    (hd : e ≤ d) (hf : Low e f) (hz : ∀ x ∈ S, f (L x) = 0) :
    ∀ w, f w = 0 := by
  obtain ⟨x, hx⟩ := hs
  induction e generalizing f with
  | zero => exact fun y => (hf.zero_degree y (L x)).trans (hz x hx)
  | succ e ih =>
    obtain ⟨g, hg⟩ := hf.differential
    have h0 : ∀ y w, g y w = 0 := by
      intro y w
      refine ih (Nat.le_of_succ_le hd) (hg.low w) ?_ y
      intro z hZ
      obtain ⟨v, hv, rfl⟩ := hL z hZ w
      exact tangent_derivative L hZ hv hd hg hz
    exact fun y => (hg.constant_of_zero h0 y (L x)).trans (hz x hx)

/-- One step of the deletion order. The Cartesian grid bound suffices
for the application and avoids a binomial rounding convention. -/
theorem small_tangent {S : Finset V} {a b d : ℕ} (hs : S.Nonempty)
    (hc : S.card < b ^ a) (hd : a * b ≤ d) :
    ∃ x ∈ S, finrank ℚ (tangent S d x) < a := by
  classical
  by_contra! h
  obtain ⟨L, hL⟩ := common_projection (fun x : ↥S => tangent S d x.val) a
    (fun x => h _ x.property)
  obtain ⟨f, hf, hz, y, hy⟩ := low_vanishing (b := b) (fun x : ↥S => L x.val) (by simpa)
  exact hy (projected_zero hs L (fun x hx => hL ⟨x,hx⟩) hd hf
    (fun x hx => hz ⟨x,hx⟩) y)

end ConnectedDS
