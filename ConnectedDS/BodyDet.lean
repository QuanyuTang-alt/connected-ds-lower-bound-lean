module

public import ConnectedDS.Model
public import ConnectedDS.Pendant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

open Border
variable {s : ℤ}

@[expose] def atSign (s : ℤ) (A : Matrix I I ℤ) := s • (1 : Matrix I I ℤ) - A

theorem abs_sign (hs : s*s = 1) : |s| = 1 := by
  rcases sign_cases hs with rfl|rfl <;> norm_num

theorem atSign_abs (A : Matrix I I ℤ) (hs : s*s = 1) :
    |(atSign s A).det| = |(signed (-s) A).det| := by
  have he : atSign s A = s • signed (-s) A := by
    rw [atSign,signed,smul_add,smul_smul,mul_neg,hs,neg_smul,one_smul,sub_eq_add_neg]
  rw [he,det_smul,abs_mul,abs_pow,abs_sign hs,one_pow,one_mul]

theorem unit_signs (A : Matrix I I ℤ) :
    Units A ↔ ∀ s : ℤ, s*s = 1 → |(atSign s A).det| = 1 := by
  constructor
  · intro h s hs
    rw [atSign_abs A hs]
    exact h _ (by rw [neg_mul_neg,hs])
  · intro h s hs
    have ht : (-s)*(-s) = 1 := by rw [neg_mul_neg,hs]
    simpa [atSign_abs A ht] using h _ ht

@[expose] def reorder (I : Type) (r : ℕ) :
    (I ⊕ ((Fin r ⊕ Fin r) ⊕ Fin r)) ≃ Vertex I r :=
  (Equiv.sumCongr (Equiv.refl I) (Equiv.sumAssoc _ _ _)).trans (Equiv.sumAssoc _ _ _).symm

theorem atSign_body (H : SimpleGraph (Site I r)) (s : ℤ) :
    (atSign s (body H)).submatrix (reorder I r) (reorder I r) =
    fromBlocks (atSign s ((H.comap Sum.inl).adjMatrix ℤ))
      (fromCols (fromCols (-((H.adjMatrix ℤ).submatrix Sum.inl Sum.inr)) 0) 0)
      (fromRows (fromRows (-((H.adjMatrix ℤ).submatrix Sum.inr Sum.inl)) 0) 0)
      (pendant (atSign s ((H.adjMatrix ℤ).submatrix Sum.inr Sum.inr)) (s • 1)) := by
  ext i j
  rcases i with i|((i|i)|i) <;> rcases j with j|((j|j)|j) <;>
    simp [atSign,reorder,body,grow,bip,pendant,Matrix.intCast_apply,Matrix.one_apply,SimpleGraph.adjMatrix,eq_comm]

theorem body_det (H : SimpleGraph (Site I r)) (hs : s*s = 1) :
    (atSign s (body H)).det = (atSign s ((H.comap Sum.inl).adjMatrix ℤ)).det * (-s)^r := by
  rw [← det_submatrix_equiv_self (reorder I r),atSign_body,
    det_two_levels _ _ _ _ _ hs,Fintype.card_fin]

theorem body_units (H : SimpleGraph (Site I r)) :
    Units (body H) ↔ Units ((H.comap Sum.inl).adjMatrix ℤ) := by
  rw [unit_signs,unit_signs]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  rw [body_det H hs,abs_mul,abs_pow,abs_neg,abs_sign hs,one_pow,mul_one]

end Input
end ConnectedDS
