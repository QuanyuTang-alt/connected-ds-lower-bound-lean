module

public import ConnectedDS.FieldTrial
public import ConnectedDS.LayerBudget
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

variable {S : Finset (Fin r)} {k K a u j C n b m d H : ℕ}
  {P : Toss I r → Prop} {U : Mode → Prop}

theorem TestRange.tail (h : TestRange G P U k u j C)
    (hu : Border.Units (G.adjMatrix ℤ)) (hg : Patterns.Uniform G a)
    (hs : ∀ i ∈ S, i.val < u) (hk : k ≤ K) (hp : ∀ σ, P σ → Rich G σ S K)
    (hr : l ≤ r) (hl : u+2*(a+u) ≤ l) (hc : C ≤ 2^d) (hb : 2+d+n ≤ (k+2)*b) :
    Rare (fun σ => P σ ∧ ∃ c, U c ∧ j+b ≤ height G σ l c) n := by
  let T := h.trial hu hg hs (by omega) hk hp
  apply (rare_scale (T.final_tail hr hl b) hc hb).mono _ le_rfl
  rintro σ ⟨hσ,c,ht,he⟩
  refine ⟨⟨σ,fun _ _ => rfl,hσ⟩,c,?_⟩
  simpa only [T,TestRange.trial,ht,ite_true] using he

theorem small_range (G : SimpleGraph I) (P : Toss I r → Prop) (u k : ℕ) :
    TestRange G P (smallMode k) k u 4 (2^(8*k+32)) := by
  refine ⟨le_rfl,fun _ h => h.1,?_⟩
  intro l _ _ σ _
  obtain ⟨T,hc,ht⟩ := small_list k
  exact ⟨T,hc,fun c h _ => ht c h⟩

@[expose] def segment (G : SimpleGraph I) (σ : Toss I r) (l : ℕ) :=
  (X G σ).submatrix (Subtype.val : live I r l → Vertex I r) (Subtype.val : live I r l → Vertex I r)

theorem level_segment : level G σ t l = left (segment G σ l) t ∅ :=
  kernel_pencil _ _ _

omit [DecidableEq I] in
theorem segment_card (hm : Fintype.card (Vertex I r) ≤ m) :
    Fintype.card (live I r l) ≤ m :=
  (Fintype.card_le_of_injective _ (@Subtype.val_injective _ (· ∈ live I r l))).trans hm

theorem ordinary_range (G : SimpleGraph I) (P : Toss I r → Prop) (u K : ℕ)
    (hm : Fintype.card (Vertex I r) ≤ m) : TestRange G P ordinary K u 4 m := by
  refine ⟨le_rfl,?_,?_⟩
  · rintro ⟨_|p,t⟩ h
    · exact .inr (fun h => h)
    · cases h
  intro l _ _ σ _
  obtain ⟨T,hc,ht⟩ := ordinary_list (A := segment G σ l) (W := ∅) (segment_card hm)
  refine ⟨T,hc,fun c h hh => ht c h ?_⟩
  rw [← level_segment]
  exact lt_of_lt_of_le (by decide : 0 < 4) hh

@[expose] def Stable (G : SimpleGraph I) (σ : Toss I r) (u H : ℕ) :=
  ∀ l, u ≤ l → l ≤ r → ∀ t : ZeroField, level G σ t l ≤ H

theorem high_range (G : SimpleGraph I) (P : Toss I r → Prop) (u K : ℕ)
    (hm : Fintype.card (Vertex I r) ≤ m) (hH : 4 ≤ H+1)
    (hp : ∀ σ, P σ → Stable G σ u H) :
    TestRange G P (highMode K) K u (H+1) (cost m*m) := by
  refine ⟨hH,fun c h => .inr h,?_⟩
  intro l hl hr σ hσ
  have ha : Adjacency (segment G σ l) := rich_submatrix G σ _
  have hz (t : ZeroField) : left (segment G σ l) t ∅ ≤ H :=
    level_segment.symm.le.trans (hp σ hσ l hl hr t)
  have hc := segment_card (l := l) hm
  obtain ⟨T,hc',ht⟩ := high_list hc (bad_primes ha.symm (bound_one ha) hc hz) hz
  refine ⟨T,hc',fun c _ hh => ht c ?_⟩
  rw [← level_segment]
  exact hh

end Input
end ConnectedDS
