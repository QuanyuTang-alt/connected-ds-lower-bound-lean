module

public import ConnectedDS.Rare
public import ConnectedDS.StrongColumns
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Polynomial Matrix Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
open Krylov
variable {Ω α β : Type} [Fintype Ω] [Fintype β] {m n : ℕ}

theorem rare_encoded (W : α → Prop) (f : α → β) (hi : ∀ x, W x → ∀ y, W y → f x = f y → x = y)
    (hc : Fintype.card β ≤ 2^m) (P : α → Ω → Prop)
    (h : ∀ x, W x → Rare (P x) (n+m)) :
    Rare (fun z => ∃ x, W x ∧ P x z) n := by
  refine rare_cover univ (by rw [card_univ];exact hc)
    (fun b z => ∃ x, W x ∧ f x = b ∧ P x z) ?_ ?_
  · rintro z ⟨x,hx,hp⟩
    exact ⟨_,mem_univ _,x,hx,rfl,hp⟩
  · intro b _
    by_cases hb : ∃ x, W x ∧ f x = b
    · obtain ⟨x,hx,rfl⟩ := hb
      apply (h x hx).mono _ le_rfl
      rintro z ⟨y,hy,he,hp⟩
      exact hi y hy x hx he ▸ hp
    · apply Rare.false_of_exclusion
      exact fun z ⟨x,hx,he,_⟩ => hb ⟨x,hx,he⟩

variable {I J K : Type} [Fintype I] [Fintype J] [DecidableEq J]
  [Field K] [Fintype K] {d b L : ℕ}

omit [Fintype K] in
theorem poly_inj {P Q : K[X]} (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (h : ∀ j : Fin (d+1), P.coeff j.val = Q.coeff j.val) : P = Q := by
  ext i
  by_cases hi : i ≤ d
  · exact h ⟨i,by omega⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < i)]

theorem rare_poly (hk : Fintype.card K ≤ 2^L) (P : K[X] → Ω → Prop)
    (h : ∀ p : K[X], p.natDegree ≤ d → Rare (P p) (n+L*(d+1))) :
    Rare (fun z => ∃ p : K[X], p.natDegree ≤ d ∧ P p z) n := by
  refine rare_encoded _ (fun p i => p.coeff (i : Fin (d+1)).val) ?_ ?_ P h
  · exact fun _ hp _ hq he => poly_inj hp hq (congrFun he)
  · rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left hk _

theorem rare_polys (hk : Fintype.card K ≤ 2^L) (P : (J → K[X]) → Ω → Prop)
    (h : ∀ p : J → K[X], (∀ j, (p j).natDegree ≤ d) → Rare (P p) (n+L*(d+1)*Fintype.card J)) :
    Rare (fun z => ∃ p : J → K[X], (∀ j, (p j).natDegree ≤ d) ∧ P p z) n := by
  refine rare_encoded _ (fun p j i => (p j).coeff (i : Fin (d+1)).val) ?_ ?_ P h
  · exact fun _ hp _ hq he => funext fun j => poly_inj (hp j) (hq j) (congrFun (congrFun he j))
  · rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hk _) _

theorem rare_sparse (hk : Fintype.card K ≤ 2^L) (hi : Fintype.card I ≤ 2^L)
    (hb : b ≤ Fintype.card I) (P : (I → K) → Ω → Prop)
    (h : ∀ x, Sparse x b → Rare (P x) (n+L*b+L*b)) :
    Rare (fun z => ∃ x, Sparse x b ∧ P x z) n := by
  let T := (univ : Finset I).powersetCard b
  have hc : T.card ≤ 2^(L*b) := by
    rw [show T = univ.powersetCard b from rfl,card_powersetCard,card_univ,pow_mul]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hi _)
  refine rare_cover T hc (fun s z => ∃ x, (∀ i ∉ s, x i = 0) ∧ P x z) ?_ ?_
  · rintro z ⟨x,⟨s,hs,hx⟩,hp⟩
    obtain ⟨t,ht,ht',he⟩ := exists_subsuperset_card_eq (subset_univ s) hs (by simpa using hb)
    exact ⟨t,mem_powersetCard.mpr ⟨ht',he⟩,x,fun i hn => hx i (mt (@ht i) hn),hp⟩
  intro s hs
  have he := (mem_powersetCard.mp hs).2
  refine rare_encoded _ (fun x : I → K => x ∘ (Subtype.val : ↥s → I)) ?_ ?_ P
    (fun x hx => h x ⟨s,he.le,hx⟩)
  · intro x hx y hy hxy
    funext i
    by_cases ht : i ∈ s
    · exact congrFun hxy ⟨i,ht⟩
    · rw [hx i ht,hy i ht]
  · rw [Fintype.card_fun,Fintype.card_coe,he,pow_mul]
    exact Nat.pow_le_pow_left hk _

end Chance
end ConnectedDS
