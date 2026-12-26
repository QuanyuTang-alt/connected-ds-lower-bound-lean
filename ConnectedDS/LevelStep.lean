module

public import ConnectedDS.NewRow
public import ConnectedDS.SiteProjection
public import ConnectedDS.Agreement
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

variable {j : Fin r}

theorem backstep (hu : Border.Units (G.adjMatrix ℤ))
    (hx : x ∈ space G σ t (j.val+1)) (hc : x (ctr j) = 0) :
    x ∈ space G σ t j.val := by
  refine ⟨?_,fun i hi => hx.2 i (live_mono (Nat.le_succ _) hi)⟩
  intro i hi
  by_cases hh : i ∈ live I r (j.val+1)
  · obtain ⟨hm,ht⟩ := (equations.mp hx).center_zero hu hc
    rcases live_diff hh hi with rfl|rfl|rfl <;> assumption
  · exact hx.1 i hh

theorem level_step (hu : Border.Units (G.adjMatrix ℤ)) (σ : Toss I r) (t : F) (j : Fin r) :
    level G σ t (j.val+1) ≤ level G σ t j.val + 1 := by
  let f : space G σ t (j.val+1) →ₗ[F] F := (LinearMap.proj (ctr j)).comp (space G σ t (j.val+1)).subtype
  let g : LinearMap.ker f →ₗ[F] space G σ t j.val := {
    toFun v := ⟨v.val.val,backstep hu v.val.2 v.2⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective g :=
    by
      intro a b h
      have hh : (g a).val = (g b).val := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hh)
  have hr := (LinearMap.range f).finrank_le
  rw [Module.finrank_self] at hr
  have hk := g.finrank_le_finrank_of_injective hi
  unfold level
  rw [← f.finrank_range_add_finrank_ker]
  omega

theorem level_start {a : ℕ} (hu : Border.Units (G.adjMatrix ℤ)) (hg : Patterns.Uniform G a)
    (σ : Toss I r) (t : F) (hl : l ≤ r) : level G σ t l ≤ a+l := by
  induction l with
  | zero => exact start_level hg σ t
  | succ l ih => exact (level_step hu σ t ⟨l,hl⟩).trans (Nat.succ_le_succ (ih (by omega)))

theorem level_update (hu : Border.Units (G.adjMatrix ℤ)) (σ : Toss I r) (t : F) (j : Fin r)
    (y : Site I r → Bool) :
    level G (Function.update σ j y) t (j.val+1) ≤ level G σ t j.val + 1 := by
  rw [(agree_update σ j y).level_eq]
  exact level_step hu _ t j

theorem nondecrease (hu : Border.Units (G.adjMatrix ℤ)) (hx : x ∈ space G σ t j.val)
    (h : level G σ t j.val ≤ level G σ t (j.val+1)) :
    bits F (σ j) ⬝ᵥ (x ∘ Sum.inl) = 0 := by
  by_contra hn
  have he : space G σ t (j.val+1) ≤ space G σ t j.val := by
    intro v hv
    exact backstep hu hv ((mul_eq_zero.mp (fresh_product hx hv)).resolve_left (neg_ne_zero.mpr hn))
  have hh := Submodule.eq_of_le_of_finrank_le he h
  rw [← hh] at hx
  have hz := hx.2 (ctr j) (Nat.lt_succ_self j.val)
  rw [hh] at hx
  rw [fresh_row hx] at hz
  exact hn (neg_eq_zero.mp hz)

theorem fails_dot (hu : Border.Units (G.adjMatrix ℤ)) (hx : x ∈ space G σ t j.val)
    {y : Site I r → Bool}
    (h : level G σ t j.val ≤ level G (Function.update σ j y) t (j.val+1)) :
    bits F y ⬝ᵥ (x ∘ Sum.inl) = 0 := by
  rw [(agree_update σ j y).level_eq] at h
  simpa only [Function.update_self] using nondecrease hu ((agree_update σ j y).mem hx) h

end Input
end ConnectedDS
