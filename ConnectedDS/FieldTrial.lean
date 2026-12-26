module

public import ConnectedDS.Rates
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

variable {S : Finset (Fin r)} {k K a u j C n b : ℕ}

@[expose] def height (G : SimpleGraph I) (σ : Toss I r) (l : ℕ) (c : Mode) := level G σ c.2 l

theorem fails_rank (hu : Border.Units (G.adjMatrix ℤ)) (σ : Toss I r) (t : F) (i : Fin r)
    (hl : 4 ≤ level G σ t i.val) :
    prob (fun y => level G σ t i.val ≤ level G (Function.update σ i y) t (i.val+1)) ≤
      1/(rate 0)^2 := by
  have hh := rare_orthogonal (LinearMap.range (project G σ t i.val))
  rw [project_rank] at hh
  rw [show (rate 0)^2 = (2:ℝ)^4 by norm_num [rate]]
  apply Rare.le
  apply hh.mono _ hl
  rintro y hy v ⟨w,rfl⟩
  rw [dotProduct_comm]
  exact fails_dot hu w.2 hy

theorem space_exists (ht : 4 ≤ level G σ t l) :
    ∃ v ∈ space G σ t l, v ≠ 0 := by
  apply Submodule.exists_mem_ne_zero_of_ne_bot
  intro he
  have hz : level G σ t l = 0 := Submodule.finrank_eq_zero.mpr he
  exact (by omega)

theorem atom_prob {D : Type} [Fintype D] [DecidableEq D] (w : D → F) (a : F) :
    Chance.atom w univ a = prob (fun y => partialSum w univ y = a) := by
  unfold Chance.atom
  congr 1
  exact Subsingleton.elim _ _

theorem fails_of_atom {i : Fin r} {b : ℝ} (hu : Border.Units (G.adjMatrix ℤ))
    (hx : x ∈ space G σ t i.val) (hp : Chance.atom (x ∘ Sum.inl) univ 0 ≤ b) :
    prob (fun y => level G σ t i.val ≤ level G (Function.update σ i y) t (i.val+1)) ≤ b := by
  apply le_trans _ hp
  rw [atom_prob]
  refine prob_mono (q := fun y => partialSum (x ∘ Sum.inl) univ y = 0) ?_
  intro y hy
  rw [← dot_bits]
  exact fails_dot hu hx hy

theorem Rich.fails (h : Rich G τ S K) (hu : Border.Units (G.adjMatrix ℤ))
    {i : Fin r} (hs : ∀ j ∈ S, j.val < i.val) (hk : k ≤ K) (ha : Agree i.val σ τ)
    (c : Mode) (ht : Quick k c) (hl : 4 ≤ height G σ i.val c) :
    prob (fun y => height G σ i.val c ≤ height G (Function.update σ i y) (i.val+1) c) ≤
      1/(rate k)^2 := by
  rcases ht with rfl|ht
  · exact fails_rank hu σ c.2 i hl
  obtain ⟨v,hv,hv'⟩ := space_exists (G := G) (σ := σ) (t := c.2) (l := i.val) hl
  exact fails_of_atom hu hv (h.atom hu hs hk c ht v (ha.mem hv) hv')

/-- A history is retained if it has a completion satisfying the desired hypotheses. -/
@[expose] def retained (P : Toss I r → Prop) (l : ℕ) (σ : Toss I r) :=
  ∃ τ, Agree l σ τ ∧ P τ

variable {P : Toss I r → Prop} {U : Mode → Prop}

structure TestRange (G : SimpleGraph I) (P : Toss I r → Prop) (U : Mode → Prop)
    (k u j C : ℕ) : Prop where
  lower : 4 ≤ j
  quick : ∀ c, U c → Quick k c
  few : ∀ l, u ≤ l → l ≤ r → ∀ σ, P σ →
    ∃ T : Finset Mode, T.card ≤ C ∧ ∀ c, U c → j ≤ height G σ l c → c ∈ T

@[expose] def TestRange.trial (h : TestRange G P U k u j C)
    (hu : Border.Units (G.adjMatrix ℤ)) (hg : Patterns.Uniform G a)
    (hs : ∀ i ∈ S, i.val < u) (hr : u ≤ r) (hk : k ≤ K) (hp : ∀ σ, P σ → Rich G σ S K) :
    Trial (Site I r → Bool) Mode r u j (a+u) (rate k) C where
  level l σ c := if U c then height G σ l c else 0
  safe := retained P
  base := rate_four _
  cap := by positivity
  start σ c := by
    split
    · exact level_start hu hg σ c.2 hr
    · exact Nat.zero_le _
  few := by
    rintro l hl hl' σ ⟨τ,he,ht⟩
    obtain ⟨T,hc,hm⟩ := h.few l hl hl' τ ht
    refine ⟨T,by exact_mod_cast hc,?_⟩
    intro c hc
    split at hc
    · rename_i hn
      apply hm c hn
      rw [height,← he.level_eq];exact hc
    · have := h.lower;omega
  parent := by
    rintro i hi σ y ⟨τ,he,ht⟩
    exact ⟨τ,fun z hz => (agree_update σ i y z hz).trans (he z (by omega)),ht⟩
  up i _ σ c y := by
    by_cases he : U c
    · simp only [he,ite_true]
      exact level_update hu σ c.2 i y
    · simp [he]
  fails := by
    rintro i hi σ c ⟨τ,he,ht⟩ hc
    by_cases hm : U c
    · simp only [hm,ite_true] at hc ⊢
      exact (hp τ ht).fails hu (fun z hz => (hs _ hz).trans_le hi) hk he c (h.quick _ hm)
        (h.lower.trans hc)
    · simp only [hm,ite_false] at hc
      have := h.lower;omega

end Input
end ConnectedDS
