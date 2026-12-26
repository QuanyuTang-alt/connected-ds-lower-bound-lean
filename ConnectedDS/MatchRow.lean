module

public import ConnectedDS.OffSheet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

variable {I : Type} [Fintype I]
theorem match_row {x y : I → ℝ} (h : ∑ i, x i = ∑ i, y i)
    (hs : ∀ i j, (x i ≠ 0 ∨ y i ≠ 0) → (x j ≠ 0 ∨ y j ≠ 0) → i = j) (i : I) : x i = y i := by
  by_cases he : x i ≠ 0 ∨ y i ≠ 0
  · rw [sum_eq_single_of_mem i (mem_univ _),sum_eq_single_of_mem i (mem_univ _)] at h
    · exact h
    · exact fun j _ hj => Classical.byContradiction (fun hh => hj (hs _ _ (.inr hh) he))
    · exact fun j _ hj => Classical.byContradiction (fun hh => hj (hs _ _ (.inl hh) he))
  · push Not at he;exact he.1.trans he.2.symm

theorem match_dot {x y : I → Label → ℝ}
    (h : ∀ f : Label → ℝ, spin ⬝ᵥ f = 0 →
      ∑ i, x i ⬝ᵥ f = ∑ i, y i ⬝ᵥ f)
    (hx : ∀ i p, Binary (x i p)) (hy : ∀ i p, Binary (y i p))
    (hb : ∀ i, |y i ⬝ᵥ spin| < 8)
    {P : I → Prop} (hs : ∀ i j, P i → P j → i = j)
    (h1 : ∀ i p, x i p ≠ 0 → P i) (h2 : ∀ i p, y i p ≠ 0 → P i)
    (i : I) : x i = y i := by
  apply rigid (hx i) (hy i) (hb i)
  intro f hf
  have hh (k : I) (he : x k ⬝ᵥ f ≠ 0 ∨ y k ⬝ᵥ f ≠ 0) : P k := by
    by_contra hn
    have ha : x k = 0 := funext fun p => by by_contra hc;exact hn (h1 _ p hc)
    have hg : y k = 0 := funext fun p => by by_contra hc;exact hn (h2 _ p hc)
    simp [ha,hg] at he
  exact match_row (h f hf) (fun j k hj hk => hs _ _ (hh j hj) (hh k hk)) i

theorem match_single {x : I → Label → ℝ} {y : Label → ℝ} {i : I}
    (h : ∀ f, spin ⬝ᵥ f = 0 → (∑ t, x t ⬝ᵥ f) = y ⬝ᵥ f)
    (hx : ∀ t p, Binary (x t p)) (hy : ∀ p, Binary (y p))
    (hb : |y ⬝ᵥ spin| < 8)
    (h1 : ∀ t p, x t p ≠ 0 → t = i) :
    ∀ t p, x t p = delta i t * y p := by
  have he : x i = y := by
    apply rigid (hx i) hy hb
    intro f hf
    rw [← h f hf,sum_eq_single_of_mem i (mem_univ _)]
    intro k _ hk
    have hz : x k = 0 := funext fun p => by by_contra hc;exact hk (h1 _ p hc)
    rw [hz,zero_dotProduct]
  intro t p
  by_cases ht : t = i
  · simp [ht,he,delta]
  · rw [not_not.mp (mt (h1 t p) ht)]
    simp [delta,Ne.symm ht]

end Cells
end ConnectedDS
