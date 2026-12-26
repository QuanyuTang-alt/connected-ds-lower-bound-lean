module

public import ConnectedDS.Ranges
public import ConnectedDS.RareFree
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

/-- The inequalities on the logarithmic and polynomial cutoffs used in all three trials. -/
structure Plan (n r a u v L K : ℕ) : Prop where
  pos : 1 ≤ K
  length : L ≤ 400*K+4
  size : n+3*r ≤ 2^L
  clock : r+1 ≤ 2^L
  first : u+2*(a+u) ≤ v
  second : v+2*(a+v) ≤ r
  strong : Enough 7 L (freq K) a n r u
  wide : 2*(7+L*sep (freq K)+1+(L+L)+L+sep (freq K))+sep (freq K) ≤ u

variable {S : Finset (Fin r)} {K a u v L : ℕ}

theorem Plan.cable (h : Plan (Fintype.card I) r a u v L K) (hg : Patterns.Uniform G a)
    (hs : S.card = u) : Rare (fun σ : Toss I r => ¬ Rich G σ S K) 6 := by
  let e (p : Fin r × I) : Fin r × Site I r := (p.1,.inl p.2)
  have he : Function.Injective e := by
    rintro ⟨i,x⟩ ⟨j,y⟩ hh
    simp [e] at hh;exact Prod.ext hh.1 hh.2
  have ht : Enough 7 L (freq K) a (Fintype.card I) (Fintype.card (Fin r)) S.card :=
    by rw [Fintype.card_fin,hs];exact h.strong
  have hc := subarray he (rare_strong hg ht)
  have hw : Rare (fun σ : Toss I r => ¬ Wide σ S (sep (freq K))) 7 := by
    have h1 := h.size
    have h2 := h.strong.sparse
    have h3 := h.wide
    apply rare_wide (L := L)
    · simp only [Site,Fintype.card_sum,Fintype.card_fin];omega
    · simp only [Site,Fintype.card_sum,Fintype.card_fin];omega
    · omega
  apply (hw.or hc).mono _ le_rfl
  intro σ hn
  exact not_and_or.mp hn

omit [DecidableEq I] in
theorem Plan.maxsize (h : Plan (Fintype.card I) r a u v L K) :
    Fintype.card (Vertex I r) ≤ 2^L := by rw [card_vertex];exact h.size

@[expose] def Good (G : SimpleGraph I) (σ : Toss I r) (S : Finset (Fin r)) (K : ℕ) :=
  Rich G σ S K ∧ ∀ c, height G σ r c ≤ 8197

variable (h : Plan (Fintype.card I) r a u v L K) (hu : Border.Units (G.adjMatrix ℤ))
    (hg : Patterns.Uniform G a) (hs : ∀ i ∈ S, i.val < u)
include h hu hg hs

theorem unstable :
    Rare (fun σ => Rich G σ S K ∧ ¬ Stable G σ v 4100) 6 := by
  let P (σ : Toss I r) := Rich G σ S K
  have ht := ordinary_range G P u K h.maxsize
  refine rare_cover (range (r+1)) (by rw [card_range];exact h.clock)
    (fun l σ => v ≤ l ∧ P σ ∧ ∃ c, ordinary c ∧ 4+4096 ≤ height G σ l c) ?_ ?_
  · rintro σ ⟨hσ,hn⟩
    unfold Stable at hn
    push Not at hn
    obtain ⟨l,hl,hr,t,ht⟩ := hn
    exact ⟨l,mem_range.mpr (by omega),hl,hσ,⟨none,t⟩,rfl,ht.le⟩
  · intro l hl
    by_cases hv : v ≤ l
    · have hb := h.length
      exact (ht.tail hu hg hs le_rfl (fun _ => id)
        (Nat.le_of_lt_succ (mem_range.mp hl)) (h.first.trans hv) le_rfl
        (by omega : 2+L+(6+L) ≤ (K+2)*4096)).mono (fun _ hh => hh.2) le_rfl
    · exact Rare.false_of_exclusion (fun _ hh => hv hh.1)

theorem excessive_small :
    Rare (fun σ => ∃ k < K, Rich G σ S K ∧ ∃ c, smallMode k c ∧ 4100 ≤ height G σ r c) 6 := by
  apply rare_layers
  intro k hk
  have hr := h.second
  exact (small_range G (fun σ => Rich G σ S K) u k).tail hu hg hs hk.le
    (fun _ => id) le_rfl (h.first.trans (by omega)) le_rfl
    (by omega : 2+(8*k+32)+(6+1+k) ≤ (k+2)*4096)

theorem excessive_high :
    Rare (fun σ => (Rich G σ S K ∧ Stable G σ v 4100) ∧
      ∃ c, highMode K c ∧ 8197 ≤ height G σ r c) 6 := by
  have hb := h.length
  have hf := h.first
  let P (σ : Toss I r) := Rich G σ S K ∧ Stable G σ v 4100
  have ht := high_range G P v K h.maxsize (H := 4100) (by decide) (fun _ h => h.2)
  exact ht.tail hu hg (fun i hi => (hs _ hi).trans_le (by omega)) le_rfl
    (fun _ h => h.1) le_rfl h.second (cost_bound L) (by omega : 2+(1+4*L)+6 ≤ (K+2)*4096)

theorem rare_bad (hc : S.card = u) :
    Rare (fun σ => ¬ Good G σ S K) 4 := by
  have h1 := (h.cable hg hc).or (unstable h hu hg hs)
  have h2 := (excessive_small h hu hg hs).or (excessive_high h hu hg hs)
  apply (h1.or h2).mono _ le_rfl
  intro σ hn
  by_contra! hh
  have hr := hh.1.1
  have ht := hh.1.2 hr
  apply hn
  refine ⟨hr,fun c => ?_⟩
  rcases cover_modes K c with ⟨k,hk,hc'⟩ | hc' | he'
  · exact (hh.2.1 k hk hr c hc').le.trans (by decide)
  · exact (hh.2.2 ⟨hr,ht⟩ c hc').le
  · have := h.pos;omega

end Input
end ConnectedDS
