module

public import ConnectedDS.EigenTests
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

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

@[expose] def exterior (x : Space U s → ℝ) (u : U) := x (.inl u)
@[expose] def piece (x : Space U s → ℝ) (i : H) := ∑ k : Fin (s i), x (.inr ⟨i,k⟩)

@[expose] def tag (U : Type) (s : H → ℕ) (i : H) : Space U s → ℝ :=
  Sum.elim 0 (fun k => if i = k.1 then 1 else 0)

@[expose] def mount (s : H → ℕ) (v : U → ℝ) : Space U s → ℝ := Sum.elim v 0

theorem outer_action (x : Space U s → ℝ) (u : U) :
    (plug s B A *ᵥ x) (.inl u) =
      (B *ᵥ exterior x) u + ∑ i, A u i * piece x i := by
  simp [plug,mulVec,dotProduct,Space,Cloud,Fintype.sum_sum_type,Fintype.sum_sigma,exterior,
    piece,Finset.mul_sum]

theorem inner_action (x : Space U s → ℝ) (i : H) (k : Fin (s i)) :
    (plug s B A *ᵥ x) (.inr ⟨i,k⟩) =
      Aᵀ i ⬝ᵥ exterior x + piece x i := by
  simp [plug,mulVec,dotProduct,Space,Cloud,Fintype.sum_sum_type,Fintype.sum_sigma,exterior,
    piece,Matrix.one_apply,ite_mul]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]

theorem plug_form (x : Space U s → ℝ) :
    x ⬝ᵥ (plug s B A *ᵥ x) = exterior x ⬝ᵥ (B *ᵥ exterior x) +
      ∑ i, (piece x i ^ 2 + 2 * piece x i * (Aᵀ i ⬝ᵥ exterior x)) := by
  rw [dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma]
  have hv (i : H) : ∑ k : Fin (s i), x (.inr ⟨i,k⟩) * (plug s B A *ᵥ x) (.inr ⟨i,k⟩) =
      piece x i * (Aᵀ i ⬝ᵥ exterior x + piece x i) := by
    simp_rw [inner_action,← Finset.sum_mul];rfl
  have ha : ∑ u : U, x (.inl u) * ∑ i, A u i * piece x i =
      ∑ i, piece x i * (Aᵀ i ⬝ᵥ exterior x) := by
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro i _
    rw [dotProduct,Finset.mul_sum]
    apply sum_congr rfl;intro u _
    simp [exterior,mul_comm,mul_left_comm,mul_assoc]
  simp_rw [hv,outer_action]
  simp only [mul_add,sum_add_distrib]
  rw [ha,add_assoc]
  change exterior x ⬝ᵥ (B *ᵥ exterior x) + _ = _
  congr 1
  simp only [sq,mul_assoc,← Finset.mul_sum]
  ring

theorem dot_tag (x : Space U s → ℝ) (i : H) :
    x ⬝ᵥ tag U s i = piece x i := by
  simp [tag,dotProduct,Space,Cloud,Fintype.sum_sum_type,Fintype.sum_sigma,piece,
    mul_ite]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]

theorem piece_tag (i j : H) :
    piece (tag U s i) j = if i = j then (s i:ℝ) else 0 := by
  by_cases h : i = j <;> simp [piece,tag,h]

theorem norm_tag (i : H) : tag U s i ⬝ᵥ tag U s i = (s i:ℝ) := by
  simp [dot_tag,piece_tag]

theorem tag_action (i : H) : plug s B A *ᵥ tag U s i =
    (s i:ℝ) • (tag U s i + mount s (Aᵀ i)) := by
  have he : exterior (tag U s i) = 0 := rfl
  funext v
  rcases v with u|⟨j,k⟩
  · rw [outer_action,he]
    simp only [piece_tag]
    simp [tag,mount,mul_ite,mul_comm]
  rw [inner_action,he,piece_tag]
  by_cases h : i=j <;> simp [h,tag,mount]

theorem dot_mount (x : Space U s → ℝ) (v : U → ℝ) :
    x ⬝ᵥ mount s v = exterior x ⬝ᵥ v := by
  simp [dotProduct,Fintype.sum_sum_type,Space,mount,exterior]

end Reader
end ConnectedDS
