module

public import ConnectedDS.Centres
public import ConnectedDS.Subarray
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Walks Chance Krylov
variable {I : Type} [Fintype I] [DecidableEq I] {r b n L l : ℕ}
  {S : Finset (Fin r)} {T : Finset (Site I r)}

@[expose] def Wide (σ : Toss I r) (S : Finset (Fin r)) (b : ℕ) : Prop :=
  ∀ (F : Type) (_ : Field F) (v : Site I r → F), v ≠ 0 →
    (∀ j ∈ S, v (.inr j) = 0 → bits F (edge σ j) ⬝ᵥ v = 0) → Spread v b

@[expose] def Thin (σ : Toss I r) (S : Finset (Fin r)) (T : Finset (Site I r)) :=
  ∃ (F : Type) (_ : Field F) (v : Site I r → F), v ≠ 0 ∧
    (∀ j ∈ S, v (.inr j) = 0 → bits F (edge σ j) ⬝ᵥ v = 0) ∧ ∀ i ∉ T, v i = 0

omit [Fintype I] in
theorem thin_rows (hs : l+l+T.card ≤ S.card) :
    ∃ f : (Fin l ⊕ Fin l) ↪ Fin r, ∀ i, f i ∈ S ∧ Sum.inr (f i) ∉ T := by
  let B := S.filter (fun j => Sum.inr j ∉ T)
  have h : (S.filter (fun j => Sum.inr j ∈ T)).card ≤ T.card :=
    card_le_card_of_injOn Sum.inr (fun _ hj => (mem_filter.mp hj).2) Sum.inr_injective.injOn
  have hb : Fintype.card (Fin l ⊕ Fin l) ≤ Fintype.card ↥B := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    have hc := card_filter_add_card_filter_not (s := S) (fun j => Sum.inr j ∈ T)
    unfold B
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hb
  exact ⟨⟨fun i => (f i).val,Subtype.val_injective.comp f.injective⟩,
    fun i => mem_filter.mp (f i).property⟩

theorem rare_thin (hi : T.card ≤ 2^L)
    (hl : n+1+(L+L)+L+T.card ≤ l) (hs : l+l+T.card ≤ S.card) :
    Rare (fun σ => Thin σ S T) n := by
  obtain ⟨f,hf⟩ := thin_rows hs
  let e (z : (Fin l ⊕ Fin l) × ↥T) := addr (f z.1) z.2.val
  have he : Function.Injective e := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    rcases addr_eq h with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Prod.ext (f.injective h1) (Subtype.ext h2)
    · exact ((hf j).2 (h1 ▸ x.property)).elim
  have hp := rare_rows (I := ↥T) (J := Fin l) (n := n)
    (by simpa using hi) (by simpa using hl)
  apply (subarray he hp).mono _ le_rfl
  rintro σ ⟨F,hF,v,hv,hx,hw⟩ h
  let _ := hF
  have hz : (fun i : ↥T => v i.val) = 0 := by
    apply h F hF
    intro j
    specialize hx (f j) (hf j).1 (hw _ (hf j).2)
    have hh : ∑ i ∈ T, bits F (edge σ (f j)) i * v i = 0 :=
      (sum_subset (subset_univ T) (fun i _ hi => by rw [hw _ hi,mul_zero])).trans hx
    rw [← sum_attach] at hh
    rw [cols,lift_bits,dotProduct]
    apply Eq.trans _ hh
    apply sum_congr rfl
    intro i _
    have hne : i.val ≠ .inr (f j) := fun h => (hf j).2 (h ▸ i.2)
    simp only [bits,Function.comp_apply,edge,ite_eq_right hne,e]
  apply hv
  funext i
  by_cases hi : i ∈ T
  · exact congrFun hz ⟨i,hi⟩
  · exact hw i hi

theorem rare_wide (hi : Fintype.card (Site I r) ≤ 2^L) (hb : b ≤ Fintype.card (Site I r))
    (hs : 2*(n+L*b+1+(L+L)+L+b)+b ≤ S.card) :
    Rare (fun σ : Toss I r => ¬ Wide σ S b) n := by
  let R := (univ : Finset (Site I r)).powersetCard b
  have hc : R.card ≤ 2^(L*b) := by
    rw [show R = univ.powersetCard b from rfl,card_powersetCard,card_univ,pow_mul]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hi _)
  apply rare_cover R hc (fun T σ => Thin σ S T)
  · intro σ h
    unfold Wide Spread at h
    push Not at h
    obtain ⟨F,hF,v,hv,hx,s,hs',hy⟩ := h
    obtain ⟨t,ht,ht',he⟩ := exists_subsuperset_card_eq (subset_univ s) hs' (by simpa using hb)
    exact ⟨t,mem_powersetCard.mpr ⟨ht',he⟩,F,hF,v,hv,hx,fun i hn => hy i (mt (@ht i) hn)⟩
  · intro T h
    have hh := (mem_powersetCard.mp h).2
    exact rare_thin (hh.le.trans (hb.trans hi)) le_rfl (by omega)

end Input
end ConnectedDS
