module

public import ConnectedDS.ZoneAt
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
variable {B d : ℕ} {R K L D X W : Type}
  {T : Board B R K L D} {a : Fin B → L} {P : Marked X K}
  {Q : Marked W (K ⊕ Code R D d)}
  [Fintype X] [Fintype W] [Fintype R]

namespace Comparison
variable (M : Comparison T a P d Q)

structure Located (M : Comparison T a P d Q) (w : W) (j : Fin B) (z : Node R) : Prop where
  has : M.Has w (kind z)
  whereAt : M.addr (kind z) w = ↑j.val
  view : ∀ f, Static f → M.probe f w = f (j,z)

theorem eval_of_slices {w : W} {j : Fin B} {z : Node R}
    (h : M.Has w (kind z)) (hj : M.addr (kind z) w = j.val)
    (hs : ∀ e r f, spin ⬝ᵥ f = 0 → M.probe (slice e r f) w = slice e r f (j,z)) :
    M.Located w j z := by
  refine ⟨h,hj,fun f hf => ?_⟩
  obtain ⟨g,hg,he⟩ := static_decomp hf
  rw [he,map_sum,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro e _
  rw [map_add,Pi.add_apply,Pi.add_apply,map_sum,map_sum,Finset.sum_apply,Finset.sum_apply,
    Finset.sum_apply,Finset.sum_apply]
  congr 1
  · apply sum_congr rfl
    intro t _
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,M.any_zone h hj]
    rfl
  · exact sum_congr rfl (fun r _ => hs _ r _ (hg e r))

theorem locate_solo {w : W} {t : Solo} {j : Fin B} (h : M.Has w (.inl t))
    (hj : M.addr (.inl t) w = j.val) : M.Located w j (.inl t) := by
  refine M.eval_of_slices h hj ?_
  intro e r f hf
  apply M.absent_slice _ hf
  rw [M.any_zone h hj]
  simp [delta]

theorem locate_cell {w : W} {r : R} {j : Fin B} (h : M.Has w (.inr r))
    (hj : M.addr (.inr r) w = j.val) :
    ∃ p, M.Located w j (.inr (r,p)) := by
  obtain ⟨p,hp⟩ := M.pin_slice (region j) r w
  refine ⟨p,M.eval_of_slices h hj ?_⟩
  intro e s f hf
  by_cases he : e = region j ∧ s = r
  · rcases he with ⟨rfl,rfl⟩
    rw [hp f hf,M.any_zone h hj]
    simp [slice,slab,sheet,delta]
  · have hz : M.probe (zone e (.inr s)) w = 0 := by
      rw [M.any_zone h hj]
      by_cases hs : s = r
      · simp [delta,show e ≠ region j from fun h => he ⟨h,hs⟩]
      · simp [delta,hs]
    rw [M.absent_slice hz hf]
    by_cases hs : s = r
    · simp [slice,slab,sheet,delta,show e ≠ region j from fun h => he ⟨h,hs⟩]
    · simp [slice,slab,sheet,delta,hs]

theorem empty_ext {t : Kind R} {w : W} (h : M.Has w t) (k : K) :
    Q.cols.col (.inl k) w = 0 := by
  rw [← M.exterior]
  have he := M.toTransport.reads (.inl k)
  change M.val.Reads ((glue P (T.core a) (T.aux a d)).cols.col (.inl k)) at he
  rw [glue_col_l] at he
  exact (M.whole t).1.exclusive he (by rintro (x|x) hx <;> simp_all) w h

end Comparison

end Cells
end ConnectedDS
