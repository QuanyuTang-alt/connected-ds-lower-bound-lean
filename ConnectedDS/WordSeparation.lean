module

public import ConnectedDS.WordBudget
public import ConnectedDS.GridBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

variable {N m k L e p : ℕ} {α β K : Type} [Fintype α] [Fintype β] [Fintype K]

omit [Fintype α] [Fintype β] [Fintype K] in
theorem RareDivisors.restrict {γ : Type} [Fintype γ]
    {D : γ → Polynomial ℤ} {d d' : ℕ} {ρ : ℝ}
    (h : RareDivisors D p d ρ) (hl : d' ≤ d) : RareDivisors D p d' ρ :=
  ⟨h.nonneg,h.nz,fun t ht hd => h.rare t ht (hd.trans hl)⟩

/-- The quantitative requirements for sampling two lists independently. -/
structure WordData (P : α → Pole) (z : β → ℤ) (N k p : ℕ) : Prop where
  prime : p.Prime
  small : p ≤ N
  injective : Function.Injective z
  numerators : window N^24 ≤ (Fintype.card β : ℝ)
  divisors : RareDivisors (fun i => (P i).D) p (listFactor k * N) (1 / window N^6)
  size : ∃ e R Z, e ≤ N ∧ BitBound N 12 R ∧ BitBound N 12 Z ∧
    (∀ i, (P i).Bound e R) ∧ (∀ j, |(z j : ℝ)| ≤ Z)

/-- One-step loss for the complete experiment. No limit is taken
with the parameters of a fixed sampling space. -/
theorem WordData.separates {P : α → Pole} {z : β → ℤ}
    (h : WordData P z N (Fintype.card K) p) (b : WordBudget N (Fintype.card K))
    (hm : m ≤ N) (hl : L ≤ N) :
    ∃ d H ε, (poleSample P z).Bound d H ∧ 0 ≤ ε ∧
      Fintype.card K * ε ≤ exp (-1 * N * √(log N)) ∧
      Sample.Separates K (poleSample P z) m L d H ε := by
  have hp : Fact p.Prime := ⟨h.prime⟩
  obtain ⟨d,R,Z,hd,hr,hz,hp',hz'⟩ := h.size
  let k := Fintype.card K
  let D := m + k * (L + k*d) + k*d
  let H := R + Z*R
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast b.large
  have hn1 : (1 : ℝ) < N := by linarith
  have hw := b.sufficient
  have h2 : 2 ≤ window N := by linarith
  have hb : BitBound N 16 H := (hr.add (hz.mul hr hn) hn).mono hn1.le (by decide)
  have ho := sample_bits b.large hm hl b.marks hb (hr.mono hn1.le (by decide))
  have hc := grid_large hn1 b.log hm b.marks
  have hd' : D ≤ listFactor k * N := listDegree_le hm hl hd
  have hr' := (Nat.cast_le (α := ℝ) |>.mpr (pairDimension_le (le_trans (by decide : 1 ≤ 2) b.large) hd')).trans b.dimension
  have hg := grid_degree hn1 b.log h2 hr' b.width
  have hx := ((list_count_bits b.large hm b.marks).mono hn1.le (by decide : 6 ≤ 32)).bits
  have ha := window_budget hw (hx.trans b.height) hg h.numerators ho.one (ho.bits.trans b.height)
  have hs := pole_step (K := K) h.injective hp' hc ha (h.divisors.restrict hd')
  have hu := window_pos N
  refine ⟨d,H,_,poleSample_bound hp' hr.one hz' hz.pos.le, ?_, ?_, hs⟩
  · positivity
  · rw [neg_mul, one_mul, neg_mul, exp_neg, ← one_div]
    exact word_error (by linarith : 1 ≤ window N) b.three (Nat.cast_nonneg _) b.plane
      (slice_prime_cost hn1 b.log h.prime.pos h.small) (by positivity)

end ConnectedDS
