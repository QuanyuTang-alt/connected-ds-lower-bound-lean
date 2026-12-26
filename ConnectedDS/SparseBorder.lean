module

public import ConnectedDS.PreBands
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

variable {V W U I K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {x n m d a b t : ℝ}

theorem bilinear_size {M : Matrix V W ℝ} (hz : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hd : ∀ i, ∑ j, M i j ≤ d) (hs : (Fintype.card V:ℝ)*d ≤ t^2) (ht : 0 ≤ t)
    (u : V → ℝ) (v : W → ℝ) (hu : u ⬝ᵥ u ≤ a) (hv : v ⬝ᵥ v ≤ a) :
    |u ⬝ᵥ (M *ᵥ v)| ≤ t*a := by
  have ha := (self_ge u).trans hu
  have hb (i : V) : (M *ᵥ v) i ^ 2 ≤ d * (v ⬝ᵥ v) := by
    apply (schwarz (M i) v).trans
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (hd i)) (self_ge _)
    apply sum_le_sum
    intro j _
    rcases hz i j with h|h <;> simp [h]
  have he := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sq_total,sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at he
  have hy := he.trans (mul_le_mul_of_nonneg_right hs (self_ge v))
  apply le_of_sq_le_sq _ (mul_nonneg ht ha)
  rw [sq_abs,mul_pow]
  refine (schwarz _ _).trans ?_
  have hh := mul_le_mul hu (hy.trans (mul_le_mul_of_nonneg_left hv (sq_nonneg _))) (self_ge _) ha
  linarith only [hh]

theorem restricted {M : Matrix (V ⊕ W) (V ⊕ W) ℝ}
    (hm : Binary M) (hd : ∀ i, ∑ j, M i (.inr j) ≤ d)
    (hs : (Fintype.card (V ⊕ W):ℝ)*d ≤ t^2) (ht : 0 ≤ t) (hd' : 0 ≤ d)
    (f : U → V ⊕ W) (hf : Function.Injective f)
    (z : V ⊕ W → ℝ) :
    |(z ∘ f) ⬝ᵥ (M.submatrix f Sum.inr *ᵥ (z ∘ Sum.inr))| ≤ t*(z ⬝ᵥ z) := by
  refine bilinear_size (fun i j => hm.bit (f i) (.inr j)) (fun i => hd (f i))
    (le_trans ?_ hs) ht _ _ ?_ ?_
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast Fintype.card_le_of_injective f hf) hd'
  · rw [← sq_total,← sq_total]
    have hh := sum_le_sum_of_subset_of_nonneg (f := fun i => z i ^ 2)
      (subset_univ (univ.image f)) (fun _ _ _ => sq_nonneg _)
    rw [sum_image hf.injOn] at hh
    exact hh
  · rw [← sq_total,← sq_total,Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (sum_nonneg (fun _ _ => sq_nonneg _))

theorem block_error {M : Matrix (V ⊕ W) (V ⊕ W) ℝ}
    (hm : Binary M) (hd : ∀ i, ∑ j, M i (.inr j) ≤ d)
    (hs : (Fintype.card (V ⊕ W):ℝ)*d ≤ t^2) (ht : 0 ≤ t) (hd' : 0 ≤ d)
    (z : V ⊕ W → ℝ) :
    |z ⬝ᵥ (M *ᵥ z) - (z ∘ Sum.inl) ⬝ᵥ (M.submatrix Sum.inl Sum.inl *ᵥ (z ∘ Sum.inl))| ≤
      3*t*(z ⬝ᵥ z) := by
  have he := abs_le.mp (restricted hm hd hs ht hd' Sum.inl Sum.inl_injective z)
  have hf := abs_le.mp (restricted hm hd hs ht hd' Sum.inr Sum.inr_injective z)
  have hh : (z ∘ Sum.inr) ⬝ᵥ (M.submatrix Sum.inr Sum.inl *ᵥ (z ∘ Sum.inl)) =
      (z ∘ Sum.inl) ⬝ᵥ (M.submatrix Sum.inl Sum.inr *ᵥ (z ∘ Sum.inr)) := by
    rw [dotProduct_mulVec,← mulVec_transpose,dotProduct_comm,transpose_submatrix]
    rw [show Mᵀ = M by ext i j;exact hm.symm j i]
  have hx : z ⬝ᵥ (M *ᵥ z) =
      (z ∘ Sum.inl) ⬝ᵥ (M.submatrix Sum.inl Sum.inl *ᵥ (z ∘ Sum.inl)) +
      (z ∘ Sum.inl) ⬝ᵥ (M.submatrix Sum.inl Sum.inr *ᵥ (z ∘ Sum.inr)) +
      ((z ∘ Sum.inr) ⬝ᵥ (M.submatrix Sum.inr Sum.inl *ᵥ (z ∘ Sum.inl)) +
      (z ∘ Sum.inr) ⬝ᵥ (M.submatrix Sum.inr Sum.inr *ᵥ (z ∘ Sum.inr))) := by
    simp only [dotProduct,mulVec,Fintype.sum_sum_type,mul_add,sum_add_distrib,submatrix_apply,
      Function.comp_apply]
    ac_rfl
  rw [hx,hh,abs_le]
  constructor <;> linarith only [he.1,he.2,hf.1,hf.2]

/-- A rank-one main term with a uniform quadratic-form error. -/
structure Bulk (M : Matrix V V ℝ) (m a : ℝ) : Prop where
  pos : 0 ≤ a
  witness : ∃ u : V → ℝ, u ⬝ᵥ u ≤ (Fintype.card V:ℝ) ∧
    m ≤ u ⬝ᵥ 1 ∧ ∀ z, |z ⬝ᵥ (M *ᵥ z) - (u ⬝ᵥ z)^2/2| ≤ a*(z ⬝ᵥ z)

theorem Bulk.mono {M : Matrix V V ℝ} (h : Bulk M m a) (hab : a ≤ b) : Bulk M m b := by
  obtain ⟨u,hu,hm,he⟩ := h.witness
  exact ⟨h.pos.trans hab,u,hu,hm,fun z =>
    (he z).trans (mul_le_mul_of_nonneg_right hab (self_ge z))⟩

theorem Bulk.extend {M : Matrix (V ⊕ W) (V ⊕ W) ℝ} {A : Matrix V V ℝ}
    (h : Bulk A m a) (he : M.submatrix Sum.inl Sum.inl = A)
    (hm : Binary M) (hd : ∀ i, ∑ j, M i (.inr j) ≤ d)
    (hs : (Fintype.card (V ⊕ W):ℝ)*d ≤ t^2) (ht : 0 ≤ t) (hd' : 0 ≤ d) :
    Bulk M m (a+3*t) := by
  obtain ⟨u,hu,hv,hq⟩ := h.witness
  refine ⟨add_nonneg h.pos (by positivity),Sum.elim u 0,?_,?_,?_⟩
  · simp [dotProduct,Fintype.sum_sum_type] at hu ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card W)]
  · simpa [dotProduct,Fintype.sum_sum_type] using hv
  intro z
  have hx : (Sum.elim u (0 : W → ℝ)) ⬝ᵥ z = u ⬝ᵥ (z ∘ Sum.inl) := by
    simp [dotProduct,Fintype.sum_sum_type]
  have h1 : (z ∘ Sum.inl) ⬝ᵥ (z ∘ Sum.inl) ≤ z ⬝ᵥ z := by
    rw [← sq_total,← sq_total,Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))
  have h2 := block_error hm hd hs ht hd' z
  rw [he] at h2
  have h3 := (hq (z ∘ Sum.inl)).trans (mul_le_mul_of_nonneg_left h1 h.pos)
  rw [hx,abs_le]
  constructor <;> linarith only [(abs_le.mp h2).1,(abs_le.mp h2).2,
    (abs_le.mp h3).1,(abs_le.mp h3).2]

end Reader
end ConnectedDS
