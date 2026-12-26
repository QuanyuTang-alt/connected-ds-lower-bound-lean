module

public import ConnectedDS.Cost
public import ConnectedDS.Contact
public import ConnectedDS.WordPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace PathPoly
variable {N j r g d B : ℕ} (hn : 256 ≤ N)
include hn

theorem small_const {a : ℤ} (h : |a| ≤ 256) : Cost N (C a) 1 := by
  apply Cost.const
  rw [pow_one]
  exact_mod_cast h.trans (by exact_mod_cast hn : (256 : ℤ) ≤ ↑N)

theorem tau_cost : Cost N tau 3 :=
  ((Cost.var (by omega : 1 ≤ N)).pow 2).sub (Cost.one N) (by omega)

theorem U_cost : Cost N U 5 := by
  have hx := Cost.var (by omega : 1 ≤ N)
  exact hx.mul ((hx.pow 2).sub (small_const hn (by decide)) (by omega))

theorem T_cost : Cost N T 7 := (small_const hn (by decide)).mul ((tau_cost hn).pow 2)

theorem factor_cost {a : ℤ} (ha : |a| ≤ (N : ℤ)^2) : Cost N (factor a) 20 :=
  ((U_cost hn).pow 2).sub ((Cost.const (by exact_mod_cast ha)).mul (T_cost hn)) (by omega)

omit hn in
@[expose] def allowed (N : ℕ) (v : ℤ × ℤ) := |v.1| ≤ (N : ℤ)^2 ∧ |v.2| ≤ (N : ℤ)^2

theorem cont_cost {s : List (ℤ × ℤ)} (hs : ∀ a ∈ s, allowed N a) :
    Cost N (cont s).1 (21*s.length) ∧ Cost N (cont s).2 (21*s.length) := by
  have hu : 1 ≤ N := by omega
  induction s with
  | nil => exact ⟨Cost.one N,Cost.zero N _⟩
  | cons a s ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    obtain ⟨ha,hb⟩ := hs a List.mem_cons_self
    have he : Cost N (C a.2) 2 := Cost.const (by exact_mod_cast hb)
    have hx := ((he.mul ((T_cost hn).pow 2)).mul h₂).mono hu
      (by omega : 2+2*7+21*s.length ≤ 20+21*s.length)
    rw [cont_cons,List.length_cons]
    exact ⟨(((factor_cost hn ha).mul h₁).minus hx (by omega)).mono hu (by omega),
      h₁.mono hu (by omega)⟩

theorem layers_cost (hl : 5^j ≤ N) (r : ℕ) :
    Cost N (Q j r) (21*(2*r)) ∧ Cost N (P j r) (21*(2*r)) := by
  have h (v : ℤ × ℤ) (hv : v ∈ layers j r) : allowed N v := by
    have ht : v = (diagonal j,weight j) ∨ v = (diagonal j,1) := by
      induction r with
      | zero => simp [layers] at hv
      | succ n ih =>
        simp only [layers,List.mem_cons] at hv
        rcases hv with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact ih h
    have hN : (256 : ℤ) ≤ N := by exact_mod_cast hn
    have hw : weight j ≤ (N : ℤ) := by unfold weight; exact_mod_cast hl
    have hp : 0 ≤ weight j := by unfold weight; positivity
    rcases ht with rfl | rfl <;> simp only [allowed,diagonal,abs_le] <;>
      constructor <;> constructor <;> nlinarith
  simpa only [Q,P,layers_length] using cont_cost hn h

theorem word_cost (hg : g ≤ N) (u : Word g d B)
    {s : List ℤ} (hs : ∀ a ∈ s, a ∈ Word.rows u) :
    Cost N (K s) (21*s.length) := by
  have h (v : ℤ × ℤ) (hv : v ∈ s.map row) : allowed N v := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨h₁,h₂⟩ := Word.row_bounds u (hs a ha)
    have hg' : (g : ℤ) ≤ N := by exact_mod_cast hg
    have hN : (256 : ℤ) ≤ N := by exact_mod_cast hn
    simp only [allowed,row,abs_le]
    constructor <;> constructor <;> nlinarith
  simpa only [K,path,List.length_map] using (cont_cost hn h).1

end PathPoly
end ConnectedDS
