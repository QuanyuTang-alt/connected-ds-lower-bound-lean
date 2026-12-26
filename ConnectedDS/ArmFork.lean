module

public import ConnectedDS.SplitTwo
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

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {A B : Matrix V V ℤ} {Z Y : Matrix V K ℤ}

structure Branch (A : Matrix V V ℤ) (x y z : V → ℤ) where
  d : V
  b : V
  a : V
  u : V
  r : V
  au : a ≠ u
  br : b ≠ r
  start : x = point a + point u
  middle : y = point b + point r
  final : z = point d
  aa : A *ᵥ point a = point b
  uu : A *ᵥ point u = point r
  bb : A *ᵥ point b = point a + point d
  rr : A *ᵥ point r = point u

theorem fork {x y z : V → ℤ} (ha : Adjacency A)
    (hx : ∀ i, 0 ≤ x i) (hy : A *ᵥ x = y) (hz : A *ᵥ y - x = z)
    (h1 : x ⬝ᵥ x = 2) (h2 : y ⬝ᵥ y = 2) (h3 : z ⬝ᵥ z = 1) (h4 : x ⬝ᵥ z = 0) :
    Nonempty (Branch A x y z) := by
  have hy' : ∀ i, 0 ≤ y i := hy ▸ image_ge ha hx
  obtain ⟨d,hd,hdx⟩ := center_point (x := x) (image_ge ha hy') (hz.symm ▸ h3) (hz.symm ▸ h4)
  have hdz : z = point d := hz.symm.trans hd
  have he : A *ᵥ y = x + point d := by rw [← hd,add_sub_cancel]
  have hd1 : (A *ᵥ y) d = 1 := by simp [he,hdx]
  obtain ⟨b,r,hbr,hm,hdb,hdr⟩ := split_vec ha hy' h2 hd1
  have hb1 : (A *ᵥ x) b = 1 := by rw [hy,hm,Pi.add_apply,here,there hbr.symm,add_zero]
  obtain ⟨a,u,hau,hs,hba,hbu⟩ := split_vec ha hx h1 hb1
  rw [hs,Pi.add_apply] at hdx
  have had : a ≠ d := by
    rintro rfl;rw [here] at hdx;linarith [point_ge u a]
  have hud : u ≠ d := by
    rintro rfl;rw [here] at hdx;linarith [point_ge a u]
  rw [hm,mulVec_add,hs] at he
  have hs' := congrFun he a
  have flip (i j : V) : A i j = A j i := congrArg (fun M : Matrix V V ℤ => M j i) ha.symm
  rw [Pi.add_apply,coord_point,coord_point,flip a b,hba,Pi.add_apply,Pi.add_apply,here,
    there hau.symm,there had.symm] at hs'
  have har : A a r = 0 := by omega
  rw [hs,mulVec_add,hm] at hy
  have hge (i : V) := image_ge ha (point_ge i)
  obtain ⟨haa,huu⟩ := split_pair (hge a) (hge u) hy
    (by rw [coord_point,hba]) (by rw [coord_point,flip r a,har])
  obtain ⟨hbb,hrr⟩ := split_extra (hge b) (hge r) he hau.symm hud
    (by rw [coord_point,flip u b,hbu]) (by rw [coord_point,har]) (by rw [coord_point,hdr])
  exact ⟨⟨d,b,a,u,r,hau,hbr,hs,hm,hdz,haa,huu,hbb,hrr⟩⟩

theorem Jets.branch (h : Jets A Z) (ha : Adjacency A) (hz : ConnectedDS.Binary Z) (i : K) :
    Nonempty (Branch A (Z.col i) ((A*Z).col i) ((center A Z).col i)) := by
  have he : Z.col i ⬝ᵥ Z.col i = (Zᵀ * Z) i i := rfl
  refine fork ha (fun j => binary_ge hz j i) (Matrix.col_mul_eq_mulVec_col ..).symm ?_
    (by rw [he,h.zz];simp) ?_ ?_ ?_
  · rw [← Matrix.col_mul_eq_mulVec_col];rfl
  · change ((A*Z)ᵀ * (A*Z)) i i = 2
    rw [h.yy];simp
  · change ((center A Z)ᵀ * center A Z) i i = 1
    rw [h.ww];simp
  · change (Zᵀ * center A Z) i i = 0
    rw [h.zw];rfl

end Arms

end Reader
end ConnectedDS
