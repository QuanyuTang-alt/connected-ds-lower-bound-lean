module

public import ConnectedDS.CellViews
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

theorem sum_box [Fintype R] (z : Solo) (c : Fin B → ℝ) :
    (∑ x : Site B R, box z c x) = ∑ j, c j := by
  simp [Fintype.sum_prod_type,Fintype.sum_sum_type,box,delta]

theorem sum_sheet [Fintype R] (r : R) (f : Fin B → Label → ℝ) :
    (∑ x, sheet r f x) = ∑ j, ∑ p, f j p := by
  simp [Fintype.sum_prod_type,Fintype.sum_sum_type,sheet,delta,ite_mul]

theorem dot_box [Fintype R] (z : Solo) (c : Fin B → ℝ) (f : Site B R → ℝ) :
    f ⬝ᵥ box z c = ∑ j, f (j,.inl z)* c j := by
  simp [dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,box,delta,ite_mul]

theorem dot_sheet [Fintype R] (r : R) (g : Fin B → Label → ℝ) (f : Site B R → ℝ) :
    f ⬝ᵥ sheet r g = ∑ j, ∑ p, f (j,.inr (r,p))* g j p := by
  simp only [dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type,sheet,mul_zero,sum_const_zero,
    zero_add]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single_of_mem r (mem_univ _)]
  · simp [delta]
  · intro s _ hs
    simp [delta,Ne.symm hs]

theorem sum_role [Fintype R] (t : Kind R) :
    (∑ x : Site B R, role t x) = B * (Sum.elim (fun _ => (1:ℝ)) (fun _ => 16) t) := by
  cases t
  · rw [role_box,sum_box];simp
  · rw [role_flat,flat,slab,sum_sheet];simp []

theorem role_binary (t : Kind R) (x : Site B R) : Binary (role t x) := delta_binary _ _
theorem zone_binary (e : Zone) (t : Kind R) (x : Site B R) : Binary (zone e t x) :=
  (role_binary _ _).mul (delta_binary _ _)

theorem box_binary {c : Fin B → ℝ} (hc : ∀ i, Binary (c i)) (z : Solo)
    (x : Site B R) : Binary (box z c x) := by
  rcases x with ⟨j,t|t⟩
  · exact (delta_binary _ _).mul (hc _)
  · exact Or.inl rfl

theorem sheet_binary {g : Fin B → Label → ℝ} (hg : ∀ i p, Binary (g i p))
    (r : R) (x : Site B R) : Binary (sheet r g x) := by
  rcases x with ⟨j,t|⟨s,p⟩⟩
  · exact Or.inl rfl
  · exact (delta_binary _ _).mul (hg j p)

@[expose] def Balanced (f : Site B R → ℝ) :=
  ∀ j r, spin ⬝ᵥ (fun p => f (j,.inr (r,p))) = 0
@[expose] def Static (f : Site B R → ℝ) :=
  Balanced f ∧ ∀ j k, region j = region k → ∀ z, f (j,z) = f (k,z)

theorem static_decomp [Fintype R] {f : Site B R → ℝ} (h : Static f) :
    ∃ g : Zone → Node R → ℝ, (∀ e r, spin ⬝ᵥ (fun p => g e (.inr (r,p))) = 0) ∧
      f = ∑ e, ((∑ z, (g e (.inl z)) • zone e (.inl z)) +
        ∑ r, slice e r (fun p => g e (.inr (r,p)))) := by
  let g (e : Zone) := if h : ∃ j : Fin B, region j = e then
    (fun z => f (h.choose,z)) else 0
  have he (j : Fin B) (z : Node R) : g (region j) z = f (j,z) := by
    have hh : ∃ k, region k = region j := ⟨j,rfl⟩
    rw [show g (region j) = _ from dite_eq_left hh]
    exact h.2 _ _ hh.choose_spec z
  refine ⟨g,?_,?_⟩
  · intro e r
    unfold g
    split
    · exact h.1 _ _
    · simp
  · funext x
    rcases x with ⟨j,z|⟨r,p⟩⟩
    · simp [zone_box,box,slice,slab,sheet,delta,he,-Fintype.sum_sum_type,-Fintype.sum_option]
    · simp [zone_box,box,slice,slab,sheet,delta,he,-Fintype.sum_sum_type,-Fintype.sum_option]

end Cells
end ConnectedDS
