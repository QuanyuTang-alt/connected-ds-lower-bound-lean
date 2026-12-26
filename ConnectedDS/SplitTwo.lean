module

public import ConnectedDS.TwinSupport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [dv : DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

variable {x y : V → ℤ} {i j : V}

theorem split_vec (ha : Adjacency A)
    (hx : ∀ i, 0 ≤ x i) (h : x ⬝ᵥ x = 2) (hi : (A *ᵥ x) i = 1) :
    ∃ a b, a ≠ b ∧ x = point a + point b ∧ A i a = 1 ∧ A i b = 0 := by
  obtain ⟨a,b,hab,he⟩ := two h hx
  rw [he,mulVec_add,Pi.add_apply,coord_point,coord_point] at hi
  have ha1 := binary_ge ha.bits i a
  have ha2 := binary_ge ha.bits i b
  by_cases he' : A i a = 1
  · exact ⟨a,b,hab,he,he',by omega⟩
  exact ⟨b,a,hab.symm,he.trans (add_comm _ _),by omega,by omega⟩

theorem center_point (hg : ∀ i, 0 ≤ y i)
    (h1 : (y-x) ⬝ᵥ (y-x) = 1) (h0 : x ⬝ᵥ (y-x) = 0) :
    ∃ d, y-x = point d ∧ x d = 0 := by
  cases Subsingleton.elim (Classical.typeDecidableEq V) dv
  obtain ⟨d,u,hu,he⟩ := signed_unit h1
  rw [he,dotProduct_single] at h0
  have hd := (mul_eq_zero.mp h0).resolve_right (abs_pos.mp (by omega))
  have he' := congrFun he d
  rw [Pi.sub_apply,hd,sub_zero,Pi.single_eq_same] at he'
  rw [abs_of_nonneg (he' ▸ hg d : 0 ≤ u)] at hu
  exact ⟨d,by rw [he,hu];rfl,hd⟩

theorem split_pair (h : ∀ k, 0 ≤ x k) (h' : ∀ k, 0 ≤ y k)
    (hh : x+y = point i+point j) (h1 : x i = 1) (h2 : x j = 0) :
    x = point i ∧ y = point j := by
  have hx : x = point i := by
    funext k
    by_cases hi : i=k
    · subst k; simp [h1]
    rw [there hi]
    by_cases hj : j=k
    · subst k;exact h2
    have he := congrFun hh k
    rw [Pi.add_apply,Pi.add_apply,there hi,there hj] at he
    linarith [h k,h' k]
  exact ⟨hx,add_left_cancel (hx ▸ hh : point i+y = point i+point j)⟩

theorem split_extra {a u d : V} (h : ∀ k, 0 ≤ x k) (h' : ∀ k, 0 ≤ y k)
    (hh : x+y = (point a+point u) + point d)
    (hua : u ≠ a) (hud : u ≠ d) (hu : x u = 0) (ha : y a = 0) (hd : y d = 0) :
    x = point a + point d ∧ y = point u := by
  have hy : y = point u := by
    funext k
    have he := congrFun hh k
    simp only [Pi.add_apply] at he
    by_cases h1 : a=k
    · subst k; rw [ha,there hua]
    rw [there h1] at he
    by_cases h2 : d=k
    · subst k;rw [hd,there hud]
    rw [there h2] at he
    by_cases h3 : u=k
    · subst k;linarith [hu]
    rw [there h3] at he ⊢
    linarith [h k,h' k]
  rw [hy,add_right_comm (point a)] at hh
  exact ⟨add_right_cancel hh,hy⟩

end Arms

end Reader
end ConnectedDS
