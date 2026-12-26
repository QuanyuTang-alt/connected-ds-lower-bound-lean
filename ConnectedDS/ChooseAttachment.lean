module

public import ConnectedDS.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section
open scoped Classical
open Real Filter
namespace ConnectedDS

variable {ι Ω α β γ : Type}

/-- Number of distinct coefficient lists lost on taking the image of their
evaluation. This is different from the number of inputs in nontrivial fibres. -/
@[expose] noncomputable def loss (s : Finset β) (f : β → γ) : ℕ :=
  s.card - (s.image f).card

/-- Sum the expected image losses before selecting the common part of the
resolvent. The choice of the part is allowed to depend on the outcome. -/
theorem choose_common_part (parts : Finset ι) (outcomes : Finset Ω)
    (hne : outcomes.Nonempty) (actual : Ω → ι) (ha : ∀ w ∈ outcomes, actual w ∈ parts)
    (L : ι → Finset β) (eval : Ω → β → γ) (bound : ℝ)
    (hmean : ∀ i ∈ parts,
      ∑ w ∈ outcomes, (loss (L i) (eval w) : ℝ) ≤ outcomes.card * bound) :
    ∃ w ∈ outcomes, (loss (L (actual w)) (eval w) : ℝ) ≤ parts.card * bound := by
  let total := fun w => ∑ i ∈ parts, loss (L i) (eval w)
  apply choose_outcome outcomes hne (fun w => loss (L (actual w)) (eval w)) total _
  · intro w hw
    exact Finset.single_le_sum (f := fun i => loss (L i) (eval w))
      (fun _ _ => Nat.zero_le _) (ha w hw)
  · simp only [total, Nat.cast_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i ∈ parts, (outcomes.card : ℝ) * bound :=
        Finset.sum_le_sum fun i hi => hmean i hi
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]

/-- Uniform separation bound for the actual common part, with no independence
assumption between the choice of this part and the chosen substitutions. -/
theorem choose_attachment (A B : Finset α) (sub : B ⊆ A)
    (parts : Finset ι) (outcomes : Finset Ω) (hne : outcomes.Nonempty)
    (actual : Ω → ι) (ha : ∀ w ∈ outcomes, actual w ∈ parts)
    (code : ι → α → β) (eval : Ω → β → γ)
    (hinj : ∀ i ∈ parts, Set.InjOn (code i) B)
    (bound : ℝ) (hmean : ∀ i ∈ parts,
      ∑ w ∈ outcomes, (loss (A.image (code i)) (eval w) : ℝ) ≤ outcomes.card * bound)
    (small : 4 * (parts.card * bound) ≤ B.card) :
    ∃ w ∈ outcomes, ∃ S : Finset α, S ⊆ B ∧ B.card ≤ 2 * S.card ∧
      ∀ x ∈ S, ∀ y ∈ A, eval w (code (actual w) y) = eval w (code (actual w) x) →
        code (actual w) y = code (actual w) x := by
  obtain ⟨w, hw, hl⟩ := choose_common_part parts outcomes hne actual ha
    (fun i => A.image (code i)) eval bound hmean
  have hx : (4 : ℝ) * (loss (A.image (code (actual w))) (eval w) : ℝ) ≤ B.card := by
    linarith
  have hnat : 4 * loss (A.image (code (actual w))) (eval w) ≤ B.card := by
    exact_mod_cast hx
  obtain ⟨S,hS,hcard,hu⟩ := select_unique B (A.image (code (actual w))) (code (actual w))
    (eval w) (fun x hx => Finset.mem_image_of_mem _ (sub hx)) (hinj _ (ha w hw)) hnat
  exact ⟨w, hw, S, hS, hcard, fun x hx y hy => hu x hx _ (Finset.mem_image_of_mem _ hy)⟩

/-- Subexponential many possible common parts and the exponential difference
between the sizes of the two families are both absorbed by the loss exponent.
An exponential bound on the number of parts already suffices here. -/
theorem eventual_selection_budget (a b c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ X Y Z : ℝ, 0 ≤ X → 0 ≤ Y →
      X ≤ exp (a * N) * Y → Z ≤ exp (b * N) →
      4 * (Z * (exp (-c * N * √(log N)) * X)) ≤ Y := by
  filter_upwards [eventual_loss_ratio (a+b) c hc] with N h
  intro X Y Z hX hY hXY hZ
  have h' : Z * X ≤ exp ((a + b) * N) * Y := by
    rw [add_mul, exp_add, mul_comm (exp (a * N)), mul_assoc]
    exact mul_le_mul hZ hXY hX (exp_pos _).le
  rw [mul_left_comm Z, ← mul_assoc]
  exact h _ Y hY h'

end ConnectedDS
