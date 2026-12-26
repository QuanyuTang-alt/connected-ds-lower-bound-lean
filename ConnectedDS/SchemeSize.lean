module

public import ConnectedDS.WordScheme
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
variable {S : Scheme} {N : ℕ}

theorem g_le_q (S : Scheme) : S.g ≤ S.q := Nat.le_mul_of_pos_right _ S.d_pos

theorem L_le_cube (S : Scheme) : S.L ≤ S.g^3 := by
  unfold L g
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem q_eq (S : Scheme) : S.q = S.g^8 := by unfold q d; ring

theorem L_le_q (S : Scheme) : S.L ≤ S.q := by
  rw [q_eq]
  exact S.L_le_cube.trans (Nat.pow_le_pow_right S.g_pos (by decide))

theorem log_g (S : Scheme) : log S.g = S.j * log 2 := by simp [g,log_pow]

theorem log_q (S : Scheme) : log S.q = 8 * log S.g := by
  rw [q_eq,Nat.cast_pow,log_pow]
  norm_num

/-- The constants in the choice of word length are fixed independently of k. -/
structure Rounded (S : Scheme) (N : ℕ) : Prop where
  j : S.j = ⌊log N / 1000000⌋₊
  B : S.B = ⌈10000000000 * width N / S.q⌉₊

theorem exists_rounded (N : ℕ) : ∃ S : Scheme, S.Rounded N := by
  let j := ⌊log N / 1000000⌋₊
  exact ⟨⟨j,⌈10000000000 * width N / (q ⟨j,0⟩)⌉₊⟩,rfl,rfl⟩

namespace Rounded
variable (h : S.Rounded N)
include h

theorem alphabet (hl : 11000000 ≤ log N) : 1024 ≤ S.g := by
  have hj := Nat.lt_floor_add_one (log N / 1000000)
  rw [← h.j] at hj
  have h10 : (10 : ℝ) ≤ S.j := by linarith
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by exact_mod_cast h10 : 10 ≤ S.j)

theorem log_lower (hl : 2000000 ≤ log N) : log N ≤ 4000000 * log S.g := by
  have hj := Nat.lt_floor_add_one (log N / 1000000)
  rw [← h.j] at hj
  rw [log_g]
  linarith only [hj,hl,mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg S.j)]

theorem log_upper (hl : 0 ≤ log N) : 100000 * log S.q ≤ log N := by
  have hj := Nat.floor_le (by positivity : 0 ≤ log N / 1000000)
  rw [← h.j] at hj
  rw [log_q,log_g]
  linarith only [hl,hj,mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg S.j)]

theorem q_power (hn : 1 ≤ (N : ℝ)) {m : ℕ} (hm : m ≤ 100000) : S.q^m ≤ N := by
  have ht := h.log_upper (log_nonneg hn)
  have hu : (1 : ℝ) ≤ S.q := by exact_mod_cast S.q_pos
  have hm' : (m : ℝ) ≤ 100000 := by exact_mod_cast hm
  have hq : (0 : ℝ) < S.q := by linarith
  have he : (S.q : ℝ)^m ≤ N := by
    rw [← log_le_log_iff (by positivity) (by linarith), log_pow]
    exact le_trans (mul_le_mul_of_nonneg_right hm' (log_nonneg hu)) ht
  exact_mod_cast he

theorem q_width (hn : (1 : ℝ) < N) : (S.q : ℝ) ≤ width N := by
  have hp : (0 : ℝ) < N := by linarith
  have hq := h.q_power hn.le (by decide : 2 ≤ 100000)
  have hq' : (S.q : ℝ) ≤ √N := le_sqrt_of_sq_le (by exact_mod_cast hq)
  have hl : √(log N) ≤ √N := Real.sqrt_le_sqrt (by linarith [log_le_sub_one_of_pos hp])
  rw [width,le_div_iff₀ (Real.sqrt_pos.mpr (log_pos hn))]
  exact (mul_le_mul hq' hl (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (mul_self_sqrt hp.le)

theorem length_bounds (hn : (1 : ℝ) < N) :
    10000000000 * width N ≤ S.r ∧ (S.r : ℝ) ≤ 10000000001 * width N := by
  have hq : (0 : ℝ) < S.q := by exact_mod_cast S.q_pos
  have hu := width_ge_one hn
  have hx := Nat.le_ceil (10000000000 * width N / S.q)
  have hy := Nat.ceil_lt_add_one
    (show 0 ≤ 10000000000 * width N / S.q from div_nonneg
      (mul_nonneg (by norm_num) (zero_le_one.trans hu)) hq.le)
  rw [← h.B] at hx hy
  rw [r,Nat.cast_mul]
  exact ⟨by linarith only [(div_le_iff₀ hq).mp hx],
    by linarith only [(lt_div_iff₀ hq).mp (sub_lt_iff_lt_add.mpr hy),h.q_width hn]⟩

end Rounded
end Scheme
end ConnectedDS
