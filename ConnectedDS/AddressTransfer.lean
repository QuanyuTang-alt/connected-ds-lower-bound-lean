module

public import ConnectedDS.ReadEdges
public import ConnectedDS.Address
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

variable {V W : Type} [Fintype V] [Fintype W]
  {A : Matrix V V ℝ} {B : Matrix W W ℝ} {u : Mirror V W}
  {x y : V → ℝ} {n m : V → ℕ} {d : ℕ}

structure Addressed (u : Mirror V W) (A : Matrix V V ℝ) (B : Matrix W W ℝ)
    (d : ℕ) (x : V → ℝ) (n : V → ℕ) : Prop where
  read : u.Reads x
  carry : u.Carries A B x
  small : ∀ i, n i < 2^d
  bits : ∀ i : Fin d, u.Reads (tag x n i.val)
  move : ∀ i : Fin d, u.Carries A B (tag x n i.val)

omit [Fintype V] in
theorem tag_y {i : ℕ} {j : V} (h : tag x n i j = 1) : x j = 1 ∧ digit (n j) i := by
  unfold tag ind at h
  split at h <;> simp_all

omit [Fintype V] in
theorem tag_n {i : ℕ} {j : V} (h : (x - tag x n i) j = 1) : x j = 1 ∧ ¬ digit (n j) i := by
  simp only [Pi.sub_apply,tag,ind] at h
  split at h <;> simp_all

theorem Addressed.match_bit (hx : Addressed u A B d x n)
    (hy : Addressed u A B d y m)
    (hb : ∀ i j, Binary (B i j)) {v w : W} (he : B v w = 1)
    (hv : u.apply x v = 1) (hw : u.apply y w = 1)
    (hr : ∀ i j, x i = 1 → y j = 1 → A i j ≠ 0 → n i = m j) (k : Fin d) :
    u.apply (tag x n k.val) v = u.apply (tag y m k.val) w := by
  have dx := hx.read.diff (hx.bits k) (tag_sub _ _ _)
  have dy := hy.read.diff (hy.bits k) (tag_sub _ _ _)
  rcases (hx.bits k).2 v with e|e <;> rcases (hy.bits k).2 w with f|f <;> rw [e,f]
  · obtain ⟨i,j,hi,hj,hij⟩ := (hy.move k).edge dx (hy.bits k) hb he
      (by rw [map_sub,Pi.sub_apply,hv,e,sub_zero]) f

    have hx' := tag_n hi
    have hy' := tag_y hj
    exact False.elim (hx'.2 (by rw [hr i j hx'.1 hy'.1 hij];exact hy'.2))
  · obtain ⟨i,j,hi,hj,hij⟩ := (hy.carry.sub (hy.move k)).edge (hx.bits k) dy hb he e
      (by rw [map_sub,Pi.sub_apply,hw,f,sub_zero])
    have hx' := tag_y hi
    have hy' := tag_n hj
    exact False.elim (hy'.2 (by rw [← hr i j hx'.1 hy'.1 hij];exact hx'.2))

theorem Addressed.match_coord (hx : Addressed u A B d x n)
    (hy : Addressed u A B d y m)
    (hb : ∀ i j, Binary (B i j)) {v w : W} (he : B v w = 1)
    (hv : u.apply x v = 1) (hw : u.apply y w = 1)
    (hr : ∀ i j, x i = 1 → y j = 1 → A i j ≠ 0 → n i = m j) :
    u.apply (coord x n) v = u.apply (coord y m) w := by
  rw [coord_expand x n hx.small,coord_expand y m hy.small,map_sum,map_sum,
    Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,hx.match_bit hy hb he hv hw hr]

theorem Addressed.constant (hx : Addressed u A B d x n) (hy : u.Reads y)
    {a : ℕ} (hc : ∀ i, y i = 1 → n i = a) {v : W}
    (hv : u.apply x v = 1) (hw : u.apply y v = 1) :
    u.apply (coord x n) v = a := by
  obtain ⟨z,hz,hyz⟩ := hx.read.hit hy v hv hw
  have ha : a < 2^d := hc z hyz ▸ hx.small z
  rw [coord_expand x n hx.small, map_sum,Finset.sum_apply, ← expand _ _ ha]
  apply sum_congr rfl
  intro k _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  congr 1
  rcases (hx.bits k).2 v with e|e
  · have ht := hx.read.diff (hx.bits k) (tag_sub _ _ _)
    obtain ⟨i,hi,hj⟩ := ht.hit hy v (by rw [map_sub,Pi.sub_apply,hv,e,sub_zero]) hw
    exact e.trans (ind_false (by rw [← hc i hj];exact (tag_n hi).2)).symm
  · obtain ⟨i,hi,hj⟩ := (hx.bits k).hit hy v e hw
    exact e.trans (ind_true (by rw [← hc i hj];exact (tag_y hi).2)).symm

end Cells
end ConnectedDS
