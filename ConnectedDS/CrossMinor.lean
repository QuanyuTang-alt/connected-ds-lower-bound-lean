module

public import ConnectedDS.Sole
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

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {F : Matrix V J ℝ} {M : Matrix V V ℝ} {Z : ℝ}

/-- A shifted adjacency matrix. -/
structure Binary (M : Matrix V V ℝ) : Prop where
  diag : ∀ i, M i i = 1
  symm : ∀ i j, M i j = M j i
  bit : ∀ i j, M i j = 0 ∨ M i j = 1

variable {s b : Finset V}

theorem Sole.no_extra (h : Support M F Z) (u : Sole F Z s b) {i : V} (hi : i ∉ b) :
    minor (gram F) (insert i s) = 0 := by
  rw [gram, ← inclusion F h.orth (insert i s)]
  apply sum_eq_zero
  intro c hc
  split_ifs with he
  · by_contra hn
    obtain ⟨h1,h2⟩ := insert_subset_iff.mp he
    exact hi (u.unique c (mem_bases.mp hc) h2 hn ▸ h1)
  rfl

theorem singular_product {A : Matrix I J ℝ} (B : Matrix J I ℝ)
    (hs : (A * Aᵀ).det = 0) : (A * B).det = 0 := by
  by_contra hn
  have hi : Function.Injective (fun v => v ᵥ* A) := by
    intro v w he
    change v ᵥ* A = w ᵥ* A at he
    have hd : (A * B)ᵀ.det ≠ 0 := by rwa [det_transpose]
    apply mulVec_injective_of_det_ne_zero hd
    rw [mulVec_transpose,mulVec_transpose,← vecMul_vecMul, ← vecMul_vecMul,he]
  have hp := (show (1 : Matrix J J ℝ).PosDef from PosDef.one).mul_mul_conjTranspose_same hi
  rw [Matrix.mul_one,conjTranspose_eq_transpose_of_trivial] at hp
  exact hp.det_pos.ne' hs

@[expose] def extra (s : Finset V) (i : V) : ↥s ⊕ Unit → V :=
  Sum.elim Subtype.val (fun _ => i)

theorem minor_extra {i : V} (hi : i ∉ s) (M : Matrix V V ℝ) :
    (M.submatrix (extra s i) (extra s i)).det = minor M (insert i s) := by
  rw [minor_insert_eq M hi]
  congr 1
  ext (j|u) (k|v) <;> rfl

theorem Sole.expand (h : Support M F Z) (u : Sole F Z s b) {i : V} (hi : i ∉ b)
    (he : part M s = 1) (j : V) :
    M i j = ∑ k : s, M i k.val * M k.val j := by
  have h0 := u.no_extra h hi
  rw [← minor_extra (fun h' => hi (u.sub h')),gram,
    submatrix_mul _ _ _ id _ Function.bijective_id] at h0
  have hd : (M.submatrix (extra s i) (extra s j)).det = 0 := by
    obtain ⟨D,hM,_⟩ := h.factor
    rw [hM, Matrix.mul_assoc, submatrix_mul _ _ _ id _ Function.bijective_id]
    exact singular_product _ h0
  have hh : M.submatrix (extra s i) (extra s j) =
      Matrix.fromBlocks (part M s) (of fun k (_ : Unit) => M k.val j)
        (of fun (_ : Unit) k => M i k.val) (of fun _ _ => M i j) := by
    ext (k|a) (l|b) <;> rfl
  rw [hh,he,det_fromBlocks_one₁₁,det_unique,Matrix.sub_apply,of_apply,
    Matrix.mul_apply,sub_eq_zero] at hd
  exact hd

theorem Sole.copy (h : Support M F Z) (u : Sole F Z s b) (a : Binary M)
    {i : V} (hi : i ∉ b) (he : part M s = 1) :
    ∃ v : s, M i = M v.val := by
  have hd := u.expand h hi he i
  rw [a.diag] at hd
  have hw (k : s) : M i k.val * M k.val i = if M i k.val = 1 then 1 else 0 := by
    rw [a.symm k.val i]
    rcases a.bit i k.val with ht|ht <;> simp [ht]
  simp_rw [hw] at hd
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hd
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (univ.filter (fun k : s => M i k.val = 1)).card = 1 by
    exact_mod_cast hd.symm)
  refine ⟨v,?_⟩
  have ha (k : s) : M i k.val = 1 ↔ k = v := by
    have hh := congrArg (fun l : Finset ↥s => k ∈ l) hv
    simpa using hh
  funext j
  rw [u.expand h hi he, sum_eq_single_of_mem v (mem_univ _),(ha v).mpr rfl,one_mul]
  intro k _ hk
  rw [(a.bit i k.val).resolve_right (mt (ha k).mp hk),zero_mul]

end Reader
end ConnectedDS
