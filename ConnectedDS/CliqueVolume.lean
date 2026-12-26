module

public import ConnectedDS.ReaderSizes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

variable {x n r k : ℝ}

variable {H : Type} [Fintype H] {p : H → ℕ}

theorem High.logs (h : High x) : 4 ≤ log (x^1950) := by
  have h1 := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h1
  rw [log_pow]
  push_cast
  linarith [log_le_log (by norm_num) h.two]

theorem volume_log {P ε : ℝ} (hp : 0 < P) (he : 0 ≤ ε)
    (hl : ∀ i, P ≤ p i) (hu : ∀ i, (p i:ℝ) ≤ P+ε*P) :
    log (volume p) ≤ (Fintype.card H:ℝ)*(log P + ε) := by
  rw [volume,Real.log_prod (fun i _ => (hp.trans_le (hl i)).ne')]
  refine (sum_le_sum (g := fun _ => log P + ε) ?_).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])
  intro i _
  refine (log_le_log (hp.trans_le (hl i)) (hu i)).trans ?_
  rw [← one_add_mul,log_mul (by positivity) hp.ne']
  linarith [log_le_sub_one_of_pos (show 0 < 1+ε by positivity)]

theorem volume_tight {P ε δ : ℝ} (hp : 0 < P) (he : 0 ≤ ε) (hd : 0 < δ)
    (ht : (Fintype.card H:ℝ)*(ε+δ) ≤ 1/200)
    (hl : ∀ i, P ≤ p i) (hu : ∀ i, (p i:ℝ) ≤ P+ε*P) :
    volume p * ((1+δ)/P)^(Fintype.card H) ≤ 101/100 := by
  have hz : 0 < volume p := prod_pos (fun i _ => hp.trans_le (hl i))
  rw [← log_le_log_iff (by positivity) (by norm_num),log_mul hz.ne' (by positivity),
    log_pow,log_div (by positivity) hp.ne']
  have hx := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (101/100)⁻¹)
  rw [log_inv] at hx
  have hd' : log (1+δ) ≤ δ := by
    linarith [log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]
  linarith only [hx,ht,volume_log hp he hl hu,
    mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg (α := ℝ) (Fintype.card H))]

namespace Sizes
variable (s : Sizes x n r (Fintype.card H))
  (hl : ∀ i, x^1950 ≤ (p i:ℝ))
  (hu : ∀ i, (p i:ℝ) ≤ x^1950+(x^75)⁻¹*x^1950)
include s hl hu

theorem tolerance_bounds :
    Tolerance (x^1950) ((x^75)⁻¹) ((x^18)⁻¹) (volume p) (Fintype.card H) := by
  have h := s.high
  refine ⟨h.lt (h.c 2) (h.dn 1950),h.logs,(h.negu 75).ge,h.lt (h.negu 75) (h.l 1),
    (h.negd 18).ge,h.le (h.negu 18) ((h.l 1).div (h.c 100)),
    h.le (((h.c 100).mul s.uk).mul (h.negu 75)) (h.negd 18),
    h.le (h.c 1) ((h.dn 1950).mul (h.negd 75)),?_,
    volume_tight (h.dn 1950).ge (h.negu 75).ge (h.negd 18).ge
      (h.le (s.uk.mul (h.plus (h.negu 75) (h.negu 18))) ((h.l 1).div (h.c 200))) hl hu⟩
  apply (volume_log (h.dn 1950).ge (h.negu 75).ge hl hu).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h.logs (h.negu 75).ge,(h.negu 75).ge]

theorem limits :
    Limits n (x^1950) ((x^75)⁻¹) ((x^18)⁻¹) ((x^10)⁻¹) (volume p) (Fintype.card H) := by
  have h := s.high
  exact ⟨s.tolerance_bounds hl hu,h.le ((h.c 10000).mul (h.up 1950)) s.dn,
    h.le ((h.c 10000000).mul ((h.up 1950).pow 2)) ((h.negd 75).mul (s.dn.pow 2)),
    h.le ((h.negu 75).mul s.un) ((h.negd 18).mul (h.dn 1950)),(h.negd 10).ge,
    h.le (h.negu 10) ((h.l 1).div (h.c 10000)),
    h.lt (((h.c 1000).mul s.uk).mul (h.negu 10)) (h.l 1),
    h.lt ((h.c 1000).mul s.uk) (h.dn 1950),
    h.le (((h.c 100).mul (h.plus s.uk (h.c 1))).mul (h.negu 18)) (h.negd 10)⟩

end Sizes

end Reader
end ConnectedDS
