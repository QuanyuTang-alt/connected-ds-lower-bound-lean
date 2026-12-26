module

public import ConnectedDS.Portion
public import ConnectedDS.CoordinateBound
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

@[expose] def links (A : Matrix U H ℝ) (i : H) := univ.filter (fun u => A u i = 1)
@[expose] def load (A : Matrix U H ℝ) (i : H) : ℝ := (links A i).card

@[expose] def islands (w : H → I) := univ.image w

structure Bands (d : I → ℝ) (o : I) (w : H → I) (p : H → ℕ) (P ρ : ℝ) : Prop where
  inj : Function.Injective w
  skip : o ∉ islands w
  small : ∀ k, k ∉ islands w → k ≠ o → |d k| ≤ ρ*P
  mid : ∀ k ∈ islands w, (1-ρ)*P ≤ d k
  slots : ∀ i, |d (w i) - (p i + 1 : ℝ)| ≤ ρ
  noninteger : ∀ i j, d (w i) ≠ (j:ℕ)

structure Narrow (s : H → ℕ) (A : Matrix U H ℝ) (P ρ : ℝ) : Prop where
  pos : 0 < P
  rho : 0 < ρ
  tiny : ρ ≤ 1/10000
  few : 1000 * (Fintype.card H:ℝ) * ρ < 1
  min : 1000*(Fintype.card H:ℝ) < P
  lower : ∀ i, (1-ρ)*P ≤ s i
  upper : ∀ i, (s i:ℝ) ≤ (1+ρ)*P
  bits : ∀ u i, A u i = 0 ∨ A u i = 1
  total : ∑ i, load A i ≤ ρ*P

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

theorem load_ge (A : Matrix U H ℝ) (i : H) : 0 ≤ load A i := Nat.cast_nonneg _

theorem load_eq (h : ∀ u i, A u i = 0 ∨ A u i = 1) (i : H) :
    Aᵀ i ⬝ᵥ Aᵀ i = load A i := by
  rw [load,links,← sum_boole, dotProduct]
  apply sum_congr rfl
  intro u _
  rcases h u i with hu|hu <;> simp [hu]

theorem links_bound (h : ∀ u i, A u i = 0 ∨ A u i = 1)
    (x : U → ℝ) {c : ℝ} (hx : ∀ j, x j ^ 2 ≤ c) (i : H) :
    (Aᵀ i ⬝ᵥ x)^2 ≤ load A i ^ 2 * c := by
  let y := fun j => A j i * x j
  have hy : Aᵀ i ⬝ᵥ x = Aᵀ i ⬝ᵥ y := by
    simp only [dotProduct];apply sum_congr rfl; intro j _
    rcases h j i with ht|ht <;> simp [y,ht]
  rw [hy]
  apply (schwarz _ _).trans
  rw [load_eq h,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (load_ge A i)
  rw [dotProduct,load,links,← sum_boole,sum_mul]
  apply sum_le_sum
  intro j _
  rcases h j i with ht|ht
  · simp [y,ht]
  simpa [sq,y,ht] using hx j

namespace Narrow
variable (c : Narrow s A P ρ)
include c

theorem positive (i : H) : 0 < s i := by
  have h1 := c.lower i
  have h2 : 0 < 1-ρ := by linarith [c.tiny]
  exact_mod_cast (mul_pos h2 c.pos).trans_le h1

theorem load_le (i : H) : load A i ≤ ρ * P :=
  (single_le_sum (fun j _ => load_ge A j) (mem_univ i)).trans c.total

theorem two (i : H) : (s i:ℝ) ≤ 2*P :=
  (c.upper i).trans (mul_le_mul_of_nonneg_right (by linarith [c.tiny]) c.pos.le)

theorem half (i : H) : P/2 ≤ (s i:ℝ) := by
  linarith [c.lower i,mul_le_mul_of_nonneg_right c.tiny c.pos.le,c.pos]

end Narrow

end Reader
end ConnectedDS
