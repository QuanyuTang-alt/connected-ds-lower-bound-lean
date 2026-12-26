module

public import ConnectedDS.PrefixSpace
public import ConnectedDS.NoUnits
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

omit [DecidableEq I] in
theorem Equations.eq_zero (h : Equations G σ t l x) (hx : x ∘ Sum.inl = 0) : x = 0 := by
  have hc (j : Fin r) : x (ctr j) = 0 := congrFun hx (.inr j)
  have hm (j : Fin r) : x (mid j) = 0 := by
    by_cases hj : j.val < l
    · simpa only [hc,hx,mul_zero,dotProduct_zero,zero_add] using (h.center j hj).symm
    · exact (h.off j (not_lt.mp hj)).2.1
  funext v
  rcases v with i | (j|j)
  · exact congrFun hx i
  · exact hm j
  · change x (endpt j) = 0
    simpa only [hm,hc,mul_zero,zero_add] using (h.middle j).symm

theorem Equations.no_root (h : Equations G σ t l x) (hu : Border.Units (G.adjMatrix ℤ))
    (ht : t*t = 1) : x = 0 := by
  have hc (j : Fin r) : x (ctr j) = 0 := by simpa [ht] using (h.pair j).symm
  have hh := no_unit_root hu ht (h.no_centres hc)
  apply h.eq_zero
  funext i
  cases i with
  | inl i => exact congrFun hh i
  | inr j => exact hc j

theorem Equations.center_zero (h : Equations G σ t l x) (hu : Border.Units (G.adjMatrix ℤ))
    {j : Fin r} (hc : x (ctr j) = 0) : x (mid j) = 0 ∧ x (endpt j) = 0 := by
  by_cases ht : t*t = 1
  · simp [h.no_root hu ht]
  have he := (mul_eq_zero.mp ((h.pair j).trans hc)).resolve_left (sub_ne_zero.mpr ht)
  exact ⟨by rw [← h.tip,he,mul_zero],he⟩

theorem Equations.dot_zero (h : Equations G σ t l x) (hu : Border.Units (G.adjMatrix ℤ))
    {j : Fin r} (hj : j.val < l) (hc : x (ctr j) = 0) :
    bits F (edge σ j) ⬝ᵥ (x ∘ Sum.inl) = 0 := by
  simpa only [hc,mul_zero,(h.center_zero hu hc).1,add_zero] using (h.center j hj).symm

omit [DecidableEq I] in
theorem cable_dot (hz : ∀ k, x (ctr k) = 0) (j : Fin r) :
    bits F (edge σ j) ⬝ᵥ (x ∘ Sum.inl) =
      liftV F (cols ℤ (cables σ) j) ⬝ᵥ (x ∘ core) := by
  simp only [dotProduct,Fintype.sum_sum_type,Function.comp_apply]
  have hz' (k : Fin r) : x (.inl (.inr k)) = 0 := hz k
  simp only [hz',mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  have he : edge σ j (.inl i) = cables σ j i := by simp [edge,addr,cables]
  simp [liftV,cols,bits,core,digit,he]

@[expose] def project (G : SimpleGraph I) (σ : Toss I r) (t : F) (l : ℕ) :
    space G σ t l →ₗ[F] (Site I r → F) where
  toFun v := v.val ∘ Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem project_rank (G : SimpleGraph I) (σ : Toss I r) (t : F) (l : ℕ) :
    finrank F (LinearMap.range (project G σ t l)) = level G σ t l := by
  apply LinearMap.finrank_range_of_inj
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  exact Subtype.ext ((equations.mp v.2).eq_zero hv)

theorem start_level {a : ℕ} (hg : Patterns.Uniform G a) (σ : Toss I r) (t : F) :
    level G σ t 0 ≤ a := by
  have hz (v : space G σ t 0) (j : Fin r) : v.val (ctr j) = 0 :=
    ((equations.mp v.2).off j (Nat.zero_le _)).1
  let f : space G σ t 0 →ₗ[F] invisible (G.adjMatrix ℤ) t ∅ := {
    toFun v := ⟨v.val ∘ core,(equations.mp v.2).no_centres (hz v),by simp⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply le_trans _ (uniform_space hg t)
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  apply Subtype.ext
  apply (equations.mp v.2).eq_zero
  funext i
  cases i with
  | inl i => exact congrFun (congrArg Subtype.val hv) i
  | inr j => exact hz v j

theorem final_space (G : SimpleGraph I) (σ : Toss I r) (t : F) :
    space G σ t r = invisible (X G σ) t ∅ := by
  have hall (v : Vertex I r) : v ∈ live I r r := by
    rcases v with (i|j)|(j|j)
    · trivial
    all_goals exact j.isLt
  ext v
  rw [space,kernel_mem]
  change _ ↔ Walks.liftM F (X G σ) *ᵥ v = t • v ∧ ∀ u ∈ (∅ : Finset (Vertex I r → ℤ)), liftV F u ⬝ᵥ v = 0
  constructor
  · intro h
    exact ⟨funext fun i => (h.2 i (hall i)).symm,by simp⟩
  · intro h
    exact ⟨fun i hi => (hi (hall i)).elim,fun i _ => (congrFun h.1 i).symm⟩

end Input
end ConnectedDS
