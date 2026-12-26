module

public import ConnectedDS.FrameRoot
public import ConnectedDS.FrameJets
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells

namespace Pads
variable {X I K J W W' : Type}
variable {P : Marked (X ⊕ I) (K ⊕ J)} {Q : Marked W (Key K J)} {e : Space X I ≃ W}
  [Fintype X] [Fintype I] [Fintype W]

open Input
variable {Y : Marked W' (Key K J)} {g : Space X I ≃ W'} [Fintype W']
  {A : Marked (X ⊕ I) (K ⊕ J)}

theorem Split.transfer (hp : Split P) (h : Frame P Q e) (hy : Frame A Y g)
    (hm : EqualMoments Q Y 2) : Split A := by
  constructor
  · intro k i
    have hh := hm.zero (old (.inl k)) (pin 2)
    rw [frame_root h,frame_root hy] at hh
    simp only [hp.1,sum_const_zero] at hh
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => col_nonneg A (Sum.inl k) (Sum.inr i))).mp
      hh.symm i (mem_univ _)
  · intro j x
    have hh := hm.zero (old (.inr j)) (pin 2)
    have hg := hm.zero (old (.inr j)) (old (.inr j))
    rw [frame_root h,frame_root hy] at hh
    rw [frame_sum h,frame_sum hy] at hg
    simp only [hp.2,sum_const_zero,zero_add,hh] at hg
    have hz : ∑ i, col A (.inr j) (.inl i) = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg (fun i _ => col_nonneg A (Sum.inr j) (Sum.inl i))).mp
      hz x (mem_univ _)

theorem of_pairs {V W L : Type} [Fintype V] [Fintype W] {P : Marked V L} {Q : Marked W L}
    (h0 : ∀ i j, col P i ⬝ᵥ col P j = col Q i ⬝ᵥ col Q j)
    (h1 : ∀ i j, col P i ⬝ᵥ nextCol P j = col Q i ⬝ᵥ nextCol Q j)
    (h2 : ∀ i j, nextCol P i ⬝ᵥ nextCol P j = nextCol Q i ⬝ᵥ nextCol Q j) :
    EqualMoments P Q 2 := by
  intro t ht i j
  have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases hcases with rfl|rfl|rfl
  · simp only [moment,walk,pow_zero,Matrix.one_mulVec];exact h0 i j
  · simp only [moment,walk,pow_one];exact h1 i j
  · have hp := walk_pairing (adjacency_graph P.graph).symm (marks P.sets) (1,i) (1,j)
    have hq := walk_pairing (adjacency_graph Q.graph).symm (marks Q.sets) (1,i) (1,j)
    simp only [walk,pow_one] at hp hq
    exact hp.symm.trans ((h2 i j).trans hq)

theorem peel (hp : Split P) (h : Frame P Q e) (hy : Frame A Y g)
    (hm : EqualMoments Q Y 2) : EqualMoments P A 2 := by
  have hs := hp.transfer h hy hm
  have h0 (i j) := (h.gram0 i j).symm.trans ((hm.zero _ _).trans (hy.gram0 i j))
  refine of_pairs h0 (fun i j => (h.gram1 i j).symm.trans
    ((hm.one _ _).trans (hy.gram1 i j))) ?_
  intro i j
  have he := hm.two (old i) (old j)
  rw [h.gram2,hy.gram2] at he
  cases i with
  | inl i => simpa only [hp.1,hs.1,zero_mul,sum_const_zero,add_zero] using he
  | inr i =>
    have hh := h0 (.inr i) j
    simp only [dotProduct,Fintype.sum_sum_type,hp.2,hs.2,zero_mul,sum_const_zero,zero_add] at hh
    rw [hh] at he
    exact add_right_cancel he

end Pads

end Cells
end ConnectedDS
