module

public import ConnectedDS.BinaryMark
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

abbrev Draw (I : Type) (r b : ℕ) := Fin (4*b) → Choice I r
variable {b K k d n L : ℕ} {S : Finset (Fin r)} {A : Finset (Choice I r)}
  {U : Mode → Prop}

omit [DecidableEq I] in
theorem hidden_mono (G : SimpleGraph I) (σ : Toss I r) (c : Mode)
    {A B : Finset (Choice I r)} (h : A ⊆ B) :
    hidden G σ c B ≤ hidden G σ c A := left_mono _ _ (image_mono _ h)

theorem Good.batch (h : Good G σ S K) (hu : Border.Units (G.adjMatrix ℤ)) (hk : k ≤ K)
    (hq : ∀ c, U c → Quick k c)
    (hc : ∃ T : Finset Mode, T.card ≤ 2^d ∧ ∀ c, U c → 0 < hidden G σ c A → c ∈ T)
    (hb : (k+2)*8197+(n+d) ≤ (k+1)*b) :
    Rare (fun x : Draw I r b => ∃ c, U c ∧ 0 < hidden G σ c (univ.image x ∪ A)) n := by
  obtain ⟨T,ht,hm⟩ := hc
  refine rare_cover T ht (fun c x => U c ∧ 0 < hidden G σ c (univ.image x ∪ A)) ?_ ?_
  · rintro x ⟨c,hc,hx⟩
    exact ⟨c,hm c hc (hx.trans_le (hidden_mono _ _ _ subset_union_right)),hc,hx⟩
  intro c _
  by_cases hh : U c
  · exact ((h.falling hu hk c (hq c hh)).rare A
      ((hidden_bound _ _ _ _).trans (h.2 c)) hb).mono (fun _ hm => hm.2) le_rfl
  · exact Rare.false_of_exclusion (fun _ hx => hh hx.1)

theorem ordinary_quick (K : ℕ) (c : Mode) (hc : ordinary c) : Quick K c := by
  rcases c with ⟨_|p,t⟩
  · exact .inr (fun h => h)
  · cases hc

theorem avoid {D : Type} [Fintype D] [Nonempty D] {P : D → Prop} (h : Rare P 1) :
    ∃ x, ¬ P x := by
  by_contra! he
  have hh := h.le
  simp only [prob,flag,he,ite_true,mean_const] at hh
  norm_num at hh

theorem Good.first_batch (h : Good G σ S K) (hu : Border.Units (G.adjMatrix ℤ))
    (hm : Fintype.card (Vertex I r) ≤ 2^L) (hl : L ≤ 400*K+4) (hb : 20000 ≤ b) :
    ∃ x : Draw I r b, (∀ t : ZeroField, left (X G σ) t ((univ.image x).image pad) = 0) ∧
      ∀ k < K, ∀ c, smallMode k c → hidden G σ c (univ.image x) = 0 := by
  have h1 := h.batch (A := ∅) hu le_rfl (ordinary_quick K)
    (ordinary_list (A := X G σ) (W := (∅ : Finset (Choice I r)).image pad) hm)
    (by nlinarith : (K+2)*8197+(2+L) ≤ (K+1)*b)
  have h2 : Rare (fun x : Draw I r b => ∃ k < K, ∃ c, smallMode k c ∧
      0 < hidden G σ c (univ.image x ∪ ∅)) 2 := by
    apply rare_layers
    intro k hk
    obtain ⟨T,hc,ht⟩ := small_list k
    exact h.batch hu hk.le (fun _ h => h.1) ⟨T,hc,fun c hc _ => ht c hc⟩
      (by nlinarith : (k+2)*8197+((2+1+k)+(8*k+32)) ≤ (k+1)*b)
  obtain ⟨x,hx⟩ := avoid (h1.or h2)
  rw [union_empty] at hx
  refine ⟨x,fun t => Nat.eq_zero_of_not_pos (fun hn => hx (.inl ⟨⟨none,t⟩,rfl,hn⟩)),?_⟩
  exact fun k hk c hc => Nat.eq_zero_of_not_pos (fun hn => hx (.inr ⟨k,hk,c,hc,hn⟩))

end Input
end ConnectedDS
