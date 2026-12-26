module

public import ConnectedDS.PrefixSpace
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

variable {j : Fin r} {v : Vertex I r → F}

omit [DecidableEq I] in
theorem fresh_dot (h : Equations G σ t j.val v) :
    bits F (edge σ j) ⬝ᵥ (v ∘ Sum.inl) = bits F (σ j) ⬝ᵥ (v ∘ Sum.inl) := by
  apply sum_congr rfl
  rintro (i|k) _
  · simp [bits,edge,addr]
  by_cases hk : k < j
  · simp [bits,edge,addr,ne_of_lt hk,not_lt.mpr hk.le]
  · have he : v (.inl (.inr k)) = 0 := (h.off _ (not_lt.mp hk)).1
    simp [he]

theorem fresh_row (hv : v ∈ space G σ t j.val) :
    (Walks.pencil (X G σ) t *ᵥ v) (ctr j) = -(bits F (σ j) ⬝ᵥ (v ∘ Sum.inl)) := by
  have h := equations.mp hv
  obtain ⟨hc,hm,_⟩ := h.off j le_rfl
  rw [Walks.pencil,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,
    hc,smul_zero,ctr_mul,hm,add_zero,zero_sub,fresh_dot h]

omit [Fintype I] [DecidableEq I] in
theorem live_mono {m : ℕ} (h : l ≤ m) : live I r l ⊆ live I r m := by
  rintro ((i|j)|(j|j)) hi
  · trivial
  all_goals exact lt_of_lt_of_le hi h

omit [Fintype I] [DecidableEq I] in
theorem live_diff {i : Vertex I r} (hi : i ∈ live I r (j.val+1)) (ho : i ∉ live I r j.val) :
    i = ctr j ∨ i = mid j ∨ i = endpt j := by
  rcases i with (i|k)|(k|k)
  · exact (ho trivial).elim
  all_goals
    change k.val < j.val+1 at hi
    change ¬k.val < j.val at ho
    have hk : k = j := Fin.ext (by omega)
    subst k
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem fresh_product (hv : v ∈ space G σ t j.val)
    (hx : x ∈ space G σ t (j.val+1)) :
    -(bits F (σ j) ⬝ᵥ (v ∘ Sum.inl))*x (ctr j) = 0 := by
  let M := Walks.pencil (X G σ) t
  have hs : Mᵀ = M := by
    unfold M
    rw [Walks.pencil,transpose_sub,transpose_smul,transpose_one,
      Walks.liftM,← Matrix.transpose_map,(X_graph G σ).symm]
  have he : v ⬝ᵥ (M *ᵥ x) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ live I r j.val
    · exact mul_eq_zero.mpr (.inr (hx.2 _ (live_mono (Nat.le_succ _) hi)))
    · exact mul_eq_zero.mpr (.inl (hv.1 _ hi))
  rw [dotProduct_mulVec,← mulVec_transpose,hs,dotProduct,sum_eq_single (ctr j)] at he
  · rw [← fresh_row hv]
    exact he
  · intro i _ hi
    by_cases hh : i ∈ live I r j.val
    · exact mul_eq_zero.mpr (.inl (hv.2 _ hh))
    by_cases hn : i ∈ live I r (j.val+1)
    · have hh' := equations.mp hv
      obtain ⟨hc,hm,ht⟩ := hh'.off j le_rfl
      apply mul_eq_zero.mpr
      left
      rcases live_diff hn hh with h|h|h
      · exact (hi h).elim
      · unfold M
        rw [h,Walks.pencil,sub_mulVec,smul_mulVec,one_mulVec,
          Pi.sub_apply,Pi.smul_apply,mid_mul,hc,hm,ht,smul_zero,add_zero,sub_self]
      · unfold M
        rw [h,Walks.pencil,sub_mulVec,smul_mulVec,one_mulVec,
          Pi.sub_apply,Pi.smul_apply,endpt_mul,hm,ht,smul_zero,sub_self]
    · exact mul_eq_zero.mpr (.inr (hx.1 _ hn))
  · simp

end Input
end ConnectedDS
