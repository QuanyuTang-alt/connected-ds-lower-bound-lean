module

public import ConnectedDS.Substitution
public import ConnectedDS.SampleBudget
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

/-- Uniform degree allowance for the pole divisibility test. -/
@[expose] def listFactor (k : ℕ) : ℕ := 1 + k * (1+k) + k

@[expose] def pairCount (k : ℕ) : ℕ := 2^k + 2^k

theorem listDegree_le {m k L N d : ℕ} (hm : m ≤ N) (hl : L ≤ N) (hd : d ≤ N) :
    m + k * (L + k*d) + k*d ≤ listFactor k * N := by
  calc
    _ ≤ N + k * (N + k*N) + k*N := by gcongr
    _ = _ := by unfold listFactor; ring

theorem pairDimension_le {k d N : ℕ} (hn : 1 ≤ N) (hd : d ≤ listFactor k * N) :
    pairDimension k d ≤ (pairCount k * (listFactor k + 1)) * N := by
  rw [pairDimension, mul_assoc, add_mul (listFactor k) 1, one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hd hn)

theorem word_error {k J A W : ℝ} (hw : 1 ≤ W) (hk : 3 * k ≤ W)
    (hk0 : 0 ≤ k) (hj : J ≤ W) (ha : A ≤ W^2) (ha0 : 0 ≤ A) :
    k * (J * A * (1 / W^6) + 2 * (1 / W^2)) ≤ 1 / W := by
  have h0 : 0 < W := zero_lt_one.trans_le hw
  have hb : J * A * (1 / W^6) ≤ 1 / W^2 := by
    calc
      _ ≤ W * W^2 * (1 / W^6) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hj ha ha0 h0.le) (by positivity)
      _ = 1 / W^3 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  calc
    _ ≤ k * (1 / W^2 + 2 * (1 / W^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) hk0
    _ = 3 * k * (1 / W^2) := by ring
    _ ≤ W * (1 / W^2) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by field_simp

structure WordBudget (N k : ℕ) : Prop where
  large : 2 ≤ N
  marks : k ≤ N
  log : 1 ≤ √(Real.log N)
  sufficient : 2000000 ≤ window N
  three : 3 * (k : ℝ) ≤ window N
  plane : (pairCount k : ℝ) ≤ window N
  height : (N : ℝ)^32 ≤ window N
  width : 2 * N ≤ window N
  dimension : ((pairCount k * (listFactor k + 1) * N : ℕ) : ℝ) ≤ window N

theorem eventually_wordBudget (k : ℕ) : ∀ᶠ N : ℕ in atTop, WordBudget N k := by
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop k, eventually_sqrt_log_ge 1,
    eventually_window_ge 2000000, eventually_window_ge (3 * (k : ℝ)),
    eventually_window_ge (pairCount k), eventually_pow_window 32, eventually_pow_window 2,
    eventually_ge_atTop (pairCount k * (listFactor k + 1))] with N hn hk hl hw ht hj hh h2 hr
  refine ⟨hn,hk,hl,hw,ht,hj,hh,?_,?_⟩
  · rw [sq] at h2
    exact (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ N by exact_mod_cast hn)
      (Nat.cast_nonneg _)).trans h2
  · rw [sq] at h2
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (Nat.cast_nonneg _)).trans h2

end ConnectedDS
