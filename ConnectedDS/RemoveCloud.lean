module

public import ConnectedDS.NarrowSizes
public import ConnectedDS.Residual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

theorem on_mount (x : U → ℝ) :
    mount s x ⬝ᵥ (plug s B A *ᵥ mount s x) = x ⬝ᵥ (B *ᵥ x) := by
  rw [plug_form]
  have hh (i : H) : piece (mount s x) i = 0 := by simp [piece,mount]
  simp [hh,show exterior (mount s x) = x from rfl]

theorem mount_norm (x : U → ℝ) : mount s x ⬝ᵥ mount s x = x ⬝ᵥ x := by
  rw [dot_mount];rfl

theorem plug_mass (s : H → ℕ) (B : Matrix U U ℝ) (A : Matrix U H ℝ)
    (hb : ∀ u i, A u i = 0 ∨ A u i = 1) (hl : ∀ i, load A i = 1) :
    massOf (plug s B A) = massOf B + ∑ i, ((s i:ℝ)^2+2*s i) := by
  have h1 (i : H) : Aᵀ i ⬝ᵥ (1:U → ℝ) = 1 := by
    rw [← hl i,← load_eq hb,dotProduct,dotProduct]
    apply sum_congr rfl
    intro u _
    rcases hb u i with h|h <;> simp [h]
  have h2 (i : H) : piece (1 : Space U s → ℝ) i = s i := by simp [piece]
  rw [massOf,plug_form,show exterior (1 : Space U s → ℝ) = 1 from rfl]
  simp only [h1,h2,mul_one,massOf]

theorem residual_mass (c : Narrow s A P ρ) (d : DenseTop D o n)
    (hl : ∀ i, load A i = 1) (hp : 1 ≤ P) (hs : 100 * (Fintype.card H:ℝ) * P ≤ n)
    (hn : 100*P ≤ n) : n^2/3 ≤ massOf B := by
  have hh := d.many
  rw [plug_mass s B A c.bits hl] at hh
  have ht (i : H) : (s i:ℝ)^2 + 2*s i ≤ 8 * P^2 := by
    nlinarith [c.two i,Nat.cast_nonneg (α := ℝ) (s i)]
  have hu := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_const,card_univ,nsmul_eq_mul] at hu
  linarith [mul_le_mul_of_nonneg_right hs c.pos.le,
    mul_le_mul_of_nonneg_right hn d.pos.le,sq_nonneg n]

variable {T t : ℝ}

theorem residual_low (ht : ∀ k, -t ≤ D.val k) (x : U → ℝ) :
    -(t * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (B *ᵥ x) := by
  rw [← on_mount (A := A) (s := s),D.quad,← mount_norm (s := s),← D.parseval,
    ← neg_mul,Finset.mul_sum]
  exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (ht k) (sq_nonneg _)

theorem residual_high (hs : ∀ i, 0 < s i) (hp : 0 < P) (ht : 0 ≤ t)
    (hu : ∀ k ∈ islands w, D.val k ≤ 2*P)
    (hv : ∀ k, k ∉ islands w → k ≠ o → D.val k ≤ t)
    (x : U → ℝ) (hx : exterior (D.vec o) ⬝ᵥ x = 0) :
    x ⬝ᵥ (B *ᵥ x) ≤ (t + 2*P*D.leak w) * (x ⬝ᵥ x) := by
  let y := mount s x
  have he (k : I) :
      D.val k * D.coef y k ^ 2 ≤ t*D.coef y k ^ 2 +
        if k ∈ islands w then 2*P*D.spill k*(x ⬝ᵥ x) else 0 := by
    split_ifs with hk
    · have h1 : D.coef y k ^ 2 ≤ D.spill k * (x ⬝ᵥ x) := by
        rw [Frame.coef,dot_mount]
        exact (schwarz _ _).trans (mul_le_mul_of_nonneg_right (D.exterior_le hs k) (self_ge _))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*P by linarith)
      linarith [mul_le_mul_of_nonneg_right (hu k hk) (sq_nonneg (D.coef y k)),
        mul_nonneg ht (sq_nonneg (D.coef y k))]
    by_cases he : k = o
    · subst k; simp [Frame.coef,y,dot_mount,hx]
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (hv k hk he) (sq_nonneg _)
  have hh := sum_le_sum (s := univ) (fun k _ => he k)
  rw [← D.quad,sum_add_distrib,← Finset.mul_sum,D.parseval,← sum_filter,
    show univ.filter (fun k => k ∈ islands w) = islands w by simp,← Finset.sum_mul,
    ← Finset.mul_sum] at hh
  rw [← on_mount (A := A) (s := s),add_mul]
  rw [show y ⬝ᵥ y = x ⬝ᵥ x from mount_norm x] at hh
  exact hh

end Reader
end ConnectedDS
