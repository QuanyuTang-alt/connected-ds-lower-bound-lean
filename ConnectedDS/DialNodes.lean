module

public import ConnectedDS.DialSync
import Mathlib.Tactic.FieldSimp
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

variable {K : Type} [Fintype K] [DecidableEq K] {x n : ℝ}
namespace Dial
variable {p : Spot K → ℕ} {α : Spot K → ℝ} {i j : K} {a b : Row K}

theorem inverse_dist {a b P : ℝ} (hp : 0 < P)
    (ha : P ≤ a) (hb : P ≤ b) (ha' : a ≤ 2*P) (hb' : b ≤ 2*P) :
    |a-b|/(4*P) ≤ |P/a - P/b| ∧ |P/a-P/b| ≤ |a-b|/P := by
  have ha0 := hp.trans_le ha
  have hb0 := hp.trans_le hb
  rw [show P/a-P/b = -(P*(a-b)/(a*b)) by field_simp;ring,abs_neg,abs_div,
    abs_mul,abs_of_pos hp,abs_of_pos (mul_pos ha0 hb0)]
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul ha' hb' hb0.le (by positivity))
      (abs_nonneg (a-b))]
  rw [div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul ha hb hp.le ha0.le) (abs_nonneg (a-b))]

namespace Sync
variable (s : Sync p α x n)
include s

theorem sample_gap (b : Option K) (i : K) {j k : Fin 51} (hj : j < k) :
    (Fintype.card K+1:ℝ)*x^1730/2 ≤ α (sample b k,i)-α (sample b j,i) := by
  have hc : phase (sample b j).1 + (Fintype.card K+1) ≤ phase (sample b k).1 := by
    have hu := Nat.mul_le_mul_right (Fintype.card K+1) (show j.val+1 ≤ k.val from hj)
    rw [Nat.add_mul,Nat.one_mul] at hu
    simp only [phase,sample]
    omega
  have hp : (phase (sample b j).1:ℝ) + (Fintype.card K+1:ℝ) ≤ phase (sample b k).1 := by
    exact_mod_cast hc
  have h := s.high
  have hh := h.le (h.plus ((h.c 4).mul (h.up 1710)) (h.c 4)) (h.dn 1730)
  linarith only [mul_le_mul_of_nonneg_right hp (h.up 1730).ge,
    (s.toClock.bound (sample b j) i).2,(s.toClock.bound (sample b k) i).1,
    (s.fine (sample b k,i)).1,(s.fine (sample b j,i)).2,hh,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) (h.up 1730).ge]

theorem nodes (b : Option K) (i : K) :
    Nodes (fun k => x^1950 / α (sample b k,i)) (spacing x (Fintype.card K)) := by
  have h := s.high
  have hp := (h.dn 1950).ge
  refine ⟨s.params.dist.ge,fun k => ?_,fun j k hj => ?_⟩
  · rw [abs_of_pos (div_pos hp (s.samples.mid _).tpos),div_le_iff₀ (s.samples.mid _).tpos]
    linarith only [hp,s.floor (sample b k,i)]
  have hv := (inverse_dist hp (s.floor (sample b j,i)) (s.floor (sample b k,i))
    (s.samples.mid _).high (s.samples.mid _).high).1
  refine le_trans ?_ hv
  rw [spacing,div_le_div_iff₀ (by positivity) (by positivity)]
  have hl : (Fintype.card K+1:ℝ)*x^1730/2 ≤ |α (sample b j,i)-α (sample b k,i)| := by
    rcases lt_or_gt_of_ne hj with he|he
    · rw [abs_sub_comm]; exact (s.sample_gap b i he).trans (le_abs_self _)
    exact (s.sample_gap b i he).trans (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_right hl hp.le]

theorem cover (l m : Spot K) :
    |x^1950/α l - x^1950/α m| ≤ 2000*spacing x (Fintype.card K) := by
  have hp := (s.high.dn 1950).ge
  apply (inverse_dist hp (s.floor l) (s.floor m) (s.samples.mid _).high (s.samples.mid _).high).2.trans
  have hu : |α l - α m| ≤ 52*(Fintype.card K+1:ℝ)*x^1730 := by
    rw [abs_le]
    constructor <;> linarith only [s.toClock.limit l,s.toClock.limit m,(s.fine l).2,
      (s.fine m).2,s.floor l,s.floor m]
  rw [spacing,← mul_div_assoc,div_le_div_iff₀ hp (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu hp.le,
    mul_nonneg (abs_nonneg (α l-α m)) hp.le]

end Sync

end Dial

end Reader
end ConnectedDS
