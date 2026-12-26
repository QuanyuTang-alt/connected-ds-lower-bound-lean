module

public import ConnectedDS.Low
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
open Module
noncomputable section
namespace ConnectedDS
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]

/-- Avoid finitely many proper hyperplanes in the rational dual. -/
theorem choose_dual (s : Finset ι) (v : ι → V) (h : ∀ i ∈ s, v i ≠ 0) :
    ∃ l : Dual ℚ V, ∀ i ∈ s, l (v i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨l, hl⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨g, hg⟩ := Projective.exists_dual_ne_zero ℚ (h i (Finset.mem_insert_self _ _))
    let bad := fun j => -l (v j) / g (v j)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert i s).image bad)
    refine ⟨l + t • g, ?_⟩
    intro j hj he
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he
    by_cases hz : g (v j) = 0
    · rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hg hz
      · exact hl j hj' (by simpa [hz] using he)
    · apply ht
      refine Finset.mem_image.mpr ⟨j, hj, (div_eq_iff hz).mpr ?_⟩
      exact (eq_neg_of_add_eq_zero_right he).symm

/-- A common projection onto a-dimensional space, surjective on each
member of a finite family of subspaces. Build the rows one at a time
and avoid finitely many forbidden values at each step. -/
theorem common_projection [Fintype ι] (T : ι → Submodule ℚ V) (a : ℕ)
    (h : ∀ i, a ≤ finrank ℚ (T i)) :
    ∃ L : V →ₗ[ℚ] Fin a → ℚ, ∀ i y, ∃ x ∈ T i, L x = y := by
  classical
  induction a with
  | zero => exact ⟨0, fun i y => ⟨0, (T i).zero_mem, Subsingleton.elim _ _⟩⟩
  | succ a ih =>
    obtain ⟨L, hl⟩ := ih fun i => Nat.le_of_succ_le (h i)
    have hn (i : ι) : ∃ v ∈ T i, v ≠ 0 ∧ L v = 0 := by
      by_contra! he
      have hi : Function.Injective (L.comp (T i).subtype) := by
        intro x y hxy
        apply Subtype.ext
        by_contra hne
        exact he _ ((T i).sub_mem x.property y.property) (sub_ne_zero.mpr hne)
          (by rw [map_sub, sub_eq_zero]; exact hxy)
      have hd := LinearMap.finrank_le_finrank_of_injective hi
      rw [Module.finrank_pi, Fintype.card_fin] at hd
      exact (Nat.not_succ_le_self _) ((h i).trans hd)
    choose v hv hv' h0 using hn
    obtain ⟨l, hne⟩ := choose_dual Finset.univ v fun j _ => hv' j
    refine ⟨l.vecCons L, ?_⟩
    intro i y
    obtain ⟨x, hx, he⟩ := hl i (fun j => y j.succ)
    let t := (y 0 - l x) / l (v i)
    refine ⟨x + t • v i, (T i).add_mem hx ((T i).smul_mem _ (hv i)), ?_⟩
    have hy : l (x + t • v i) = y 0 := by
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hne i (Finset.mem_univ _))]
      abel
    have hx' : L (x + t • v i) = fun j => y j.succ := by
      rw [map_add, he, map_smul, h0, smul_zero, add_zero]
    rw [LinearMap.vecCons_apply, hy, hx']
    exact funext (Fin.cases rfl (fun _ => rfl))

end ConnectedDS
