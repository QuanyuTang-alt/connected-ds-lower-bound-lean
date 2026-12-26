module

public import ConnectedDS.RowSums
import Mathlib.Tactic.FieldSimp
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

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

structure Ordered (p : L × K → ℕ) (α : L × K → ℝ) (o : L) (g W n P : ℝ) : Prop where
  pos : 0 < g
  width : g ≤ W
  low : ∀ i, 0 < α (o,i)
  later : ∀ a, a ≠ o → ∀ i j, 0 < (p (a,j):ℝ)-α (o,i) ∧ (p (a,j):ℝ)-α (o,i) ≤ W
  order : ∀ a i j, i ≠ j → p (o,i) ≤ p (o,j) → (p (a,i):ℝ)+g ≤ p (a,j)
  budget : 8 * (10*n/P^2) < g/W^2

theorem rise {a b : ℕ} {t : ℝ} (ha : 0 < (a:ℝ)-t) (hh : (a:ℝ)+g ≤ b)
    (hg : 0 < g) (hb : (b:ℝ)-t ≤ W) :
    weight t a + g/W^2 ≤ weight t b := by
  have h1 : 0 < (b:ℝ)-t := by linarith
  have h2 : 0 < W := by linarith
  have he : weight t b - weight t a = ((b:ℝ)-a)/(((b:ℝ)-t)*(a-t)) := by
    rw [weight,weight,← neg_sub (b:ℝ),← neg_sub (a:ℝ)]
    field_simp
    ring
  have hl : g/W^2 ≤ weight t b - weight t a := by
    rw [he]
    apply div_le_div₀ (by linarith) (by linarith) (by positivity)
    rw [sq]
    exact mul_le_mul hb (by linarith) ha.le h2.le
  linarith

theorem skipped {a : ℕ} {t : ℝ} (ht : 0 < t) (ha : 0 < (a:ℝ)-t)
    (hg : 0 < g) (hw : g ≤ W) (hh : (a:ℝ)-t ≤ W) : weight t a + g/W^2 ≤ 0 := by
  have hp : 0 < W := by linarith
  have he : g/W^2 ≤ 1/W := by
    rw [div_le_div_iff₀ (by positivity) hp]
    linarith [mul_le_mul_of_nonneg_right hw hp.le]
  rw [weight,← neg_sub (a:ℝ),div_neg]
  linarith [one_div_le_one_div_of_le ha hh,one_div_pos.mpr ht]

theorem packet_hit (hr : ∀ r, Function.Injective (fun j => f (r,j)))
    {r : L} {i : K} {u : U} (hi : u = f (r,i)) (t : ℝ) :
    packet p f u t r = weight t (p (r,i)) := by
  rw [packet,sum_eq_single_of_mem i (mem_univ _)]
  · simp [hi]
  intro j _ hj
  have hn : u ≠ f (r,j) := fun h => hj (hr r (h.symm.trans hi))
  simp [hn]

end Reader
end ConnectedDS
