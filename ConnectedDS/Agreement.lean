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

@[expose] def Agree (l : ℕ) (σ τ : Toss I r) := ∀ j : Fin r, j.val < l → σ j = τ j

omit [Fintype I] [DecidableEq I] in
theorem agree_update (σ : Toss I r) (k : Fin r) (y : Site I r → Bool) :
    Agree k.val σ (Function.update σ k y) :=
  fun j hj => (Function.update_of_ne (ne_of_lt (show j < k from hj)) y σ).symm

omit [Fintype I] [DecidableEq I] in
theorem Agree.restrict {m : ℕ} (h : Agree l σ τ) (hm : m ≤ l) : Agree m σ τ :=
  fun j hj => h j (hj.trans_le hm)

omit [DecidableEq I] in
theorem Agree.dot (h : Agree l σ τ) (j : Fin r) (hj : j.val < l)
    (hx : ∀ k : Fin r, l ≤ k.val → x (ctr k) = 0) :
    bits F (edge σ j) ⬝ᵥ (x ∘ Sum.inl) = bits F (edge τ j) ⬝ᵥ (x ∘ Sum.inl) := by
  apply sum_congr rfl
  rintro (i|k) _
  · simp [bits,edge,addr,h j hj]
  by_cases hk : k.val < l
  · by_cases h' : j < k <;> simp [bits,edge,addr,h',h j hj,h k hk]
  · have he : x (.inl (.inr k)) = 0 := hx k (not_lt.mp hk)
    simp [he]

theorem Agree.mem (h : Agree l σ τ) (hx : x ∈ space G σ t l) : x ∈ space G τ t l := by
  have he := equations.mp hx
  refine equations.mpr ⟨he.off,?_,?_,he.middle,he.tip⟩
  · rw [he.base]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases hj : j.val < l
    · have hc : cables σ j = cables τ j := by funext i; simp [cables,h j hj]
      simp [cols,hc]
    · simp [(he.off _ (not_lt.mp hj)).1]
  · intro j hj
    rw [← h.dot j hj (fun k hk => (he.off k hk).1)]
    exact he.center j hj

theorem Agree.space_eq (h : Agree l σ τ) (G : SimpleGraph I) (t : F) :
    space G σ t l = space G τ t l :=
  le_antisymm (fun _ => h.mem) (fun _ => Agree.mem (fun j hj => (h j hj).symm))

theorem Agree.level_eq (h : Agree l σ τ) (G : SimpleGraph I) (t : F) :
    level G σ t l = level G τ t l := by rw [level,level,h.space_eq]

end Input
end ConnectedDS
