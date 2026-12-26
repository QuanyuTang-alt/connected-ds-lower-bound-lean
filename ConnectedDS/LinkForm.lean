module

public import ConnectedDS.LinkWeights
public import ConnectedDS.SymbolChain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Scheme
open QuaternionWord Links
variable {S : Scheme} (h : 1024 ≤ S.g) (v : Fin (2^S.j))

theorem chain_form_ll (i j : Index) :
    (S.chainArray h).form v (.inl i) (.inl j) =
      if i = j then 12 * (S.L : ℝ) else 0 := by
  have ht : total (symbolMatrix v) (.inl i) ≤ 12 * S.L := total_le v _
  simp only [Rectangle.form,chainArray,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Links.sign,columnWeight,ite_mul,zero_mul,one_mul,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,mem_univ,↓reduceIte]
  by_cases he : i = j
  · subst j
    simp only [total] at ht
    simp [Nat.cast_sub ht,total]
  · simp [he,Ne.symm he]

theorem chain_form_rr (i j : Index) :
    (S.chainArray h).form v (.inr i) (.inr j) =
      if i = j then 12 * (S.L : ℝ) else 0 := by
  have ht : total (symbolMatrix v) (.inr i) ≤ 12 * S.L := total_le v _
  simp only [Rectangle.form,chainArray,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Links.sign,columnWeight,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq,mem_univ,↓reduceIte]
  by_cases he : i = j
  · subst j
    simp only [total] at ht
    simp [Nat.cast_sub ht,total]
  · simp [he,Ne.symm he]

theorem chain_form_lr (i j : Index) :
    (S.chainArray h).form v (.inl i) (.inr j) = symbol v i j := by
  simp only [Rectangle.form,chainArray,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Links.sign,columnWeight,ite_mul,zero_mul,one_mul,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,mem_univ,↓reduceIte]
  simp [symbol]
  simpa using sgn_mul (symbolMatrix v i j)

theorem chain_form_rl (i j : Index) :
    (S.chainArray h).form v (.inr i) (.inl j) = symbol v j i := by
  rw [← chain_form_lr h]
  unfold Rectangle.form
  exact sum_congr rfl (fun _ _ => by ring)

end Scheme
end ConnectedDS
