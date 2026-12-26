module

public import ConnectedDS.Assigned
public import ConnectedDS.BandResolvent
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

variable {K : Type} [Fintype K] [DecidableEq K] {v : K → U} {t : ℝ}

@[expose] def EigenAt (M : Matrix V V ℝ) (t : ℝ) := ∃ x : V → ℝ, x ≠ 0 ∧ M *ᵥ x = t • x

theorem Frame.has (D : Frame M I) (k : I) : EigenAt M (D.val k) := by
  refine ⟨D.vec k,?_,D.eigen k⟩
  intro he
  have h := D.unit k
  rw [he,zero_dotProduct] at h
  exact zero_ne_one h

theorem EigenAt.pull {N : Matrix J J ℝ} (h : EigenAt M t) (e : J ≃ V)
    (he : M.submatrix e e = N) : EigenAt N t := by
  subst N
  obtain ⟨x,hx,he⟩ := h
  refine ⟨x ∘ e,fun ht => hx (by
    funext i; obtain ⟨j,rfl⟩ := e.surjective i;exact congrFun ht j),?_⟩
  funext j
  have ht := e.sum_comp (fun i => M (e j) i * x i)
  exact ht.trans (congrFun he (e j))

theorem direct_comp (v : K → U) (f : H → K) :
    direct (v ∘ f) = direct v * direct f := by
  ext i j
  rw [Matrix.mul_apply]
  simp [direct,mul_ite]

theorem direct_pull (hv : Function.Injective v) (x : K → ℝ) (j : K) :
    (direct v *ᵥ x) (v j) = x j := by
  simp [mulVec,dotProduct,direct,hv.eq_iff,ite_mul]

theorem direct_push (v : K → U) (A : Matrix U U ℝ) (x : K → ℝ) (j : K) :
    (A *ᵥ (direct v *ᵥ x)) (v j) = (A.submatrix v v *ᵥ x) j := by
  rw [mulVec_mulVec]
  have he : A * direct v = A.submatrix id v := by
    ext i j
    simp [Matrix.mul_apply,direct,mul_ite]
  rw [he]
  rfl

theorem eigen_outer {x : Space U s → ℝ} {f : H → K}
    (hx : join s B (v ∘ f) *ᵥ x = t • x) :
    t • (t • exterior x) = B *ᵥ (t • exterior x) + t • (direct v *ᵥ (direct f *ᵥ piece x)) := by
  rw [mulVec_smul,← smul_add,mulVec_mulVec,← direct_comp]
  apply congrArg (t • ·)
  funext u
  have hh := congrFun hx (.inl u)
  rw [join,outer_action] at hh
  exact hh.symm

theorem eigen_inner {x : Space U s → ℝ} {f : H → U}
    (hx : join s B f *ᵥ x = t • x) (i : H) :
    (t-s i)*t*piece x i = s i * (t • exterior x) (f i) := by
  have he (j : Fin (s i)) : t*x (.inr ⟨i,j⟩) = exterior x (f i) + piece x i := by
    have hh := congrFun hx (.inr ⟨i,j⟩)
    rw [join,inner_action,direct_dot] at hh
    exact hh.symm
  have ht := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  rw [← Finset.mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  rw [Pi.smul_apply,smul_eq_mul]
  unfold piece at *
  linarith [congrArg (t*·) ht]

end Reader
end ConnectedDS
