module

public import ConnectedDS.SparseBorder
public import ConnectedDS.PowerBounds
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

variable {V W U I K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {x n m d a b t : ℝ}

theorem Bulk.base {M : Matrix V V ℝ} (h : Bulk M m a) (hb : Binary M)
    (hc : (Fintype.card V:ℝ) ≤ n) (hn : 0 < n) (ht : 0 < t)
    (he : a ≤ t/2) (hu : t ≤ n/100000) (hm : n-m ≤ n/100000) : Base M n t := by
  obtain ⟨u,hv,hs,hq⟩ := h.witness
  refine ⟨hb,hc,hn,ht,by linarith,?_,?_,?_,u,?_⟩
  · have hx : 99999*n/100000 ≤ u ⬝ᵥ 1 := by linarith
    have hy := pow_le_pow_left₀ (by positivity) hx 2
    have hz := (abs_le.mp (hq 1)).1
    rw [total_ones] at hz
    have hw := mul_le_mul (show a ≤ n/200000 by linarith) hc
      (Nat.cast_nonneg _) (by positivity)
    unfold massOf
    linarith only [hy,hz,hw,sq_nonneg n]
  · intro z
    linarith only [(abs_le.mp (hq z)).1,sq_nonneg (u ⬝ᵥ z),
      mul_le_mul_of_nonneg_right he (self_ge z)]
  · intro z
    have hh := (schwarz u z).trans (mul_le_mul_of_nonneg_right (hv.trans hc) (self_ge z))
    linarith only [(abs_le.mp (hq z)).2,hh,mul_le_mul_of_nonneg_right he (self_ge z)]
  intro z hz
  have hh := (abs_le.mp (hq z)).2
  rw [hz] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right he (self_ge z)]

theorem Bulk.extend_large {M : Matrix (V ⊕ W) (V ⊕ W) ℝ} {A : Matrix V V ℝ}
    (h : Bulk A m a) (he : M.submatrix Sum.inl Sum.inl = A)
    (hm : Binary M) (hx : High x) (hc : (Fintype.card (V ⊕ W):ℝ) ≤ x^2001)
    (hd : ∀ i, ∑ j, M i (.inr j) ≤ x^8) : Bulk M m (a+3*x^1010) := by
  refine h.extend he hm hd ?_ (hx.up 1010).ge (hx.up 8).ge
  exact (mul_le_mul_of_nonneg_right hc (hx.up 8).ge).trans
    (hx.le ((hx.up 2001).mul (hx.up 8)) ((hx.dn 1010).pow 2))

theorem Bulk.extend_short {M : Matrix (V ⊕ W) (V ⊕ W) ℝ} {A : Matrix V V ℝ}
    (h : Bulk A m a) (he : M.submatrix Sum.inl Sum.inl = A)
    (hm : Binary M) (hx : High x) (hc : (Fintype.card (V ⊕ W):ℝ) ≤ x^2001)
    (hd : (Fintype.card W:ℝ) ≤ x^8) : Bulk M m (a+3*x^1010) := by
  apply h.extend_large he hm hx hc
  intro i
  exact le_trans (by simpa using sum_le_sum (s := univ) (fun j _ => hm.le i (.inr j))) hd

end Reader
end ConnectedDS
