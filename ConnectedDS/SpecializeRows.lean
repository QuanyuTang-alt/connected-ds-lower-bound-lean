module

public import ConnectedDS.RowDivisibility
public import Mathlib.Algebra.Polynomial.Roots

public section
open Matrix Polynomial Finset
noncomputable section
namespace ConnectedDS
variable {ι β α : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq α]

theorem sum_multiplicity_le {K : Type} [Field K] (p : K[X]) {z : β → K}
    (hz : Function.Injective z) :
    ∑ b, rootMultiplicity (z b) p ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (s := univ) (f := fun a => rootMultiplicity a p) hz.injOn]
  simp_rw [← count_roots]
  let s := univ.image z ∪ p.roots.toFinset
  calc
    _ ≤ ∑ t ∈ s, p.roots.count t := sum_le_sum_of_subset (subset_union_left)
    _ = p.roots.card := Multiset.sum_count_eq_card
      (fun t ht => mem_union_right _ (Multiset.mem_toFinset.mpr ht))
    _ ≤ _ := card_roots' _

/-- A nonzero evaluation determinant controls the sum of the losses
over all distinct specializations. -/
theorem specialization_losses (M : Matrix ι ι ℚ[X]) (hn : M.det ≠ 0)
    {z : β → ℚ} (hz : Function.Injective z) (g : β → ι → α)
    (he : ∀ b i j, g b i = g b j →
      M.map (evalRingHom (z b)) i = M.map (evalRingHom (z b)) j) :
    ∑ b, (Fintype.card ι - (univ.image (g b)).card) ≤ M.det.natDegree := by
  refine le_trans (sum_le_sum fun b _ => ?_) (sum_multiplicity_le _ hz)
  rw [le_rootMultiplicity_iff hn]
  exact det_dvd_collisions (evalRingHom (z b))
    (fun u => ⟨C u, eval_C⟩) (fun _ h => dvd_iff_isRoot.mpr h) M (g b) (he b)

@[expose] def rationalEval (t : ℚ) : ℤ[X] →+* ℚ :=
  (evalRingHom t).comp (mapRingHom (Int.castRingHom ℚ))

theorem integer_specialization_losses (M : Matrix ι ι ℤ[X]) (hn : M.det ≠ 0)
    {z : β → ℚ} (hz : Function.Injective z) (g : β → ι → α)
    (he : ∀ b i j, g b i = g b j →
      M.map (rationalEval (z b)) i = M.map (rationalEval (z b)) j) :
    ∑ b, (Fintype.card ι - (univ.image (g b)).card) ≤ M.det.natDegree := by
  let φ := mapRingHom (Int.castRingHom ℚ)
  have hd : (M.map φ).det = M.det.map (Int.castRingHom ℚ) := (φ.map_det M).symm
  have hm : (M.map φ).det ≠ 0 := hd.symm ▸
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℚ))).mpr hn
  refine (specialization_losses (M.map φ) hm hz g (fun b i j h => he b i j h)).trans ?_
  rw [hd]
  exact natDegree_map_le

end ConnectedDS
