module

public import ConnectedDS.GraphCard
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Equiv
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Orbit
variable {I : Type} [Fintype I] [DecidableEq I] {n r L w : ℕ}

@[expose] def Fixed (G : SimpleGraph I) (e : Perm I) :=
  ∀ i j, G.Adj i j ↔ G.Adj (e i) (e j)

variable {S T : Finset I}

@[expose] def patch (S T : Finset I) (G : SimpleGraph I)
    (x : S → T → Bool) : SimpleGraph I where
  Adj i j := i ≠ j ∧
    ((i ∈ S ∧ j ∈ T) ∨ (j ∈ S ∧ i ∈ T) →
      ((∃ h g, x ⟨i,h⟩ ⟨j,g⟩ = true) ∨ (∃ h g, x ⟨j,h⟩ ⟨i,g⟩ = true))) ∧
    (¬((i ∈ S ∧ j ∈ T) ∨ (j ∈ S ∧ i ∈ T)) → G.Adj i j)
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm,fun h' => (h.2.1 h'.symm).symm,fun h' =>
      (h.2.2 (fun h'' => h' h''.symm)).symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem patch_inside (G : SimpleGraph I) (x : S → T → Bool) (hd : Disjoint S T)
    (i : S) (j : T) : (patch S T G x).Adj i j ↔ x i j = true := by
  have hi : i.val ∉ T := disjoint_left.mp hd i.2
  have hj : j.val ∉ S := disjoint_right.mp hd j.2
  have hn : i.val ≠ j.val := by rintro h;exact hi (h.symm ▸ j.2)
  simp [patch,hn,i.2,j.2,hi,hj]

omit [Fintype I] [DecidableEq I] in
theorem patch_outside (G : SimpleGraph I) (x : S → T → Bool) {i j : I}
    (h : ¬((i ∈ S ∧ j ∈ T) ∨ (j ∈ S ∧ i ∈ T))) : (patch S T G x).Adj i j ↔ G.Adj i j := by
  exact ⟨fun hh => hh.2.2 h, fun he => ⟨he.ne, fun hh => (h hh).elim, fun _ => he⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem patch_unique {G H : SimpleGraph I} {e : Perm I} {x y : S → T → Bool}
    (hG : Fixed G e) (hH : Fixed H e) (hd : Disjoint S T)
    (he : ∀ i ∈ S, e i ∉ S ∧ e i ∉ T) (hp : patch S T G x = patch S T H y) :
    G = H ∧ x = y := by
  have hout (i j : I) (h : ¬((i ∈ S ∧ j ∈ T) ∨ (j ∈ S ∧ i ∈ T))) :
      G.Adj i j ↔ H.Adj i j := by rw [← patch_outside G x h,hp,patch_outside H y h]
  constructor
  · ext i j
    by_cases h : (i ∈ S ∧ j ∈ T) ∨ (j ∈ S ∧ i ∈ T)
    · rw [hG,hH]
      apply hout
      rcases h with ⟨hi,_⟩|⟨hj,_⟩
      · simp [(he _ hi).1,(he _ hi).2]
      · simp [(he _ hj).1,(he _ hj).2]
    exact hout i j h
  · funext i j
    apply Bool.eq_iff_iff.mpr
    rw [← patch_inside G x hd i j,hp,patch_inside H y hd i j]

theorem fixed_card (e : Perm I) (U : Finset (SimpleGraph I))
    (he : ∀ i ∈ S, e i ∉ S ∧ e i ∉ T) (hd : Disjoint S T) :
    (U.filter (fun G => Fixed G e)).card * 2^(S.card*T.card) ≤ 2^(Fintype.card I).choose 2 := by
  let f (z : SimpleGraph I × (S → T → Bool)) := patch S T z.1 z.2
  let A := U.filter (fun G => Fixed G e)
  have hh : Set.InjOn f ↑(A ×ˢ (univ : Finset (S → T → Bool))) := by
    intro z hz w hw h
    have h' := patch_unique (mem_filter.mp (mem_product.mp hz).1).2
      (mem_filter.mp (mem_product.mp hw).1).2 hd he h
    exact Prod.ext h'.1 h'.2
  have hc := card_le_univ ((A ×ˢ univ).image f)
  rw [card_image_iff.mpr hh,card_product,card_univ,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe,Fintype.card_coe,← pow_mul,mul_comm T.card,graph_card] at hc
  exact hc

end Orbit
end ConnectedDS
