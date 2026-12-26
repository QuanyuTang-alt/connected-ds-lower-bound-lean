module

public import ConnectedDS.Profile
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

open PathPoly
variable {I J H : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {p q : ℤ[X]} {f : ℝ → ℝ}

@[expose] def Realized (A : Matrix I J ℝ) (x : I → ℝ) (p : ℤ[X]) (f : ℝ → ℝ) :=
  Profile (shift (signedLevels A)) (levelZero (Sum.elim x 0)) p
    (fun t => ev t U * ev t tau * f t)

theorem Profile.transfer {G : Matrix I I ℝ} {x : I → ℝ}
    (h : Profile (gramPencil G) x p f) {A : Matrix I J ℝ} (hg : A*Aᵀ = G)
    {n : ℕ} (hn : Fintype.card J = Fintype.card I + n) (hp : q = p * U^n) :
    Realized A x q f := by
  unfold Realized
  subst G q
  have hh := h.levels (by omega)
  rwa [hn,Nat.add_sub_cancel_left] at hh

theorem Profile.pull {G : Matrix I I ℝ} {x : I → ℝ}
    (h : Profile (gramPencil G) x p f) (e : H ≃ I) :
    Profile (gramPencil (G.submatrix e e)) (x ∘ e) p f := by
  have hh := h.reindex e
  simp only [gram_reindex] at hh
  exact hh

end ConnectedDS
