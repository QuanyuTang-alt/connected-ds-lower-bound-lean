module

public import ConnectedDS.FixedSheet
public import ConnectedDS.Stamps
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

namespace Board
variable (T : Board B R K L D) (a : Fin B → L) [Fintype R]

@[expose] def variation (s r : R) (i : Axis) (j : Fin B) :=
  if T.mobile s r then amplitude (T.value s r (a j)) i - amplitude 0 i else 0

theorem expansion (r : R) {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) :
    T.net a *ᵥ flat r f = T.fixed r f +
      ∑ s, ∑ i, ((wave i ⬝ᵥ f)/16) • slab s (T.variation a s r i) (wave i) := by
  funext v
  rcases v with ⟨j,z|⟨s,p⟩⟩
  · rw [T.flat_top]
    simp [fixed,slab,sheet]
  · rw [T.flat_row,Pi.add_apply,Finset.sum_apply,sum_eq_single_of_mem s (mem_univ _)]
    · by_cases hm : T.mobile s r = true
      · simp only [fixed,hm,ite_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,slab,
          sheet,delta,variation,one_mul]
        exact delta_block _ _ hf
      · simp [fixed,hm,slab,sheet,variation]
    · intro s' _ hs; simp [slab,sheet,delta,hs]

omit [Fintype R] in
theorem variation_linear (s r : R) (i : Axis) (hm : T.mobile s r = true)
    {x y : D} (hx : ∀ l, T.flag x l = ind (T.value s r l = 1))
    (hy : ∀ l, T.flag y l = ind (T.value s r l = -1)) :
    slab s (T.variation a s r i) (wave i) =
      (amplitude 1 i-amplitude 0 i) • slab s (T.bitval a x) (wave i) +
      (amplitude (-1) i-amplitude 0 i) • slab s (T.bitval a y) (wave i) := by
  funext v
  rcases v with ⟨j,z|⟨t,p⟩⟩
  · simp [slab,sheet]
  · simp only [slab,sheet,variation,hm,ite_true,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      bitval,hx,hy]
    rcases T.va s r (a j) with e|e|e <;> norm_num [e,ind] <;> ring

theorem compare_expansion {a b : Fin B → L} {U V : (Site B R → ℝ) →ₗ[ℝ] ℝ}
    (hs : ∀ f, Static f → U f = V f)
    (hm : ∀ s l i, U (slab s (T.bitval a l) (wave i)) =
      V (slab s (T.bitval b l) (wave i)))
    (r : R) {f : Label → ℝ} (hf : spin ⬝ᵥ f = 0) :
    U (T.net a *ᵥ flat r f) = V (T.net b *ᵥ flat r f) := by
  rw [T.expansion a r hf,T.expansion b r hf,map_add,map_add,hs _ (T.fixed_static r hf),
    map_sum,map_sum]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  by_cases h : T.mobile s r = true
  · obtain ⟨x,hx⟩ := T.positive _ _ h
    obtain ⟨y,hy⟩ := T.negative _ _ h
    rw [T.variation_linear a s r i h hx hy,T.variation_linear b s r i h hx hy]
    simp only [map_add,map_smul,hm]
  · have he : T.variation a s r i = T.variation b s r i := by funext j;simp [variation,h]
    rw [he]
    have hz : slab s (T.variation b s r i) (wave i) = 0 := by
      funext v;rcases v with ⟨j,z|⟨t,p⟩⟩ <;> simp [slab,sheet,variation,h]
    rw [hz,map_zero,map_zero]

end Board

end Cells
end ConnectedDS
