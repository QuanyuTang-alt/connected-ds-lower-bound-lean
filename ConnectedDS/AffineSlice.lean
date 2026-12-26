module

public import ConnectedDS.RankPrime
public import ConnectedDS.AffineMinor
public import ConnectedDS.SpecializeRows
public import ConnectedDS.ChooseAttachment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
open Real Polynomial Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS
variable {α β ι J : Type} [Fintype ι] [Fintype β] [Fintype J]

theorem loss_restrict (g : ι → α) (s : Finset ι) :
    loss univ g ≤ (Fintype.card ι - s.card) +
      (Fintype.card (↥s) - (univ.image (fun i : ↥s => g i.val)).card) := by
  have h : (univ.image (fun i : ↥s => g i.val)).card ≤ (univ.image g).card := by
    apply card_le_card
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image_of_mem _ (mem_univ i.val)
  rw [loss, card_univ, Fintype.card_coe]
  omega

/-- Explicit budget for the two error terms in the projection step.
The height is a bound on paired integral output coordinates. -/
structure AffineBudget (m d P B : ℕ) (H ε : ℝ) : Prop where
  prime : 2 ≤ P
  weight : 0 < primeWeight P
  height : 1 ≤ H
  nonneg : 0 ≤ ε
  reduction : log ((m : ℝ) + 1) + d * log H ≤ ε * primeWeight P
  roots : ((d * (P+1) : ℕ) : ℝ) ≤ ε * B

namespace Affine

/-- The actual scalar specialization of a paired point. -/
@[expose] def readLine (t : ℚ) (x : J ⊕ J → ℤ) (k : J) :=
  (x (.inl k) : ℚ) + t * x (.inr k)

omit [Fintype J] in
theorem rationalEval_line (t : ℚ) (x : J ⊕ J → ℤ) (k : J) :
    rationalEval t (line x k) = readLine t x k := by
  simp [rationalEval, line, readLine]

/-- No collisions forced by the chosen prime are counted twice. First
discard the rank deficit, then sum multiplicities over the parameters. -/
theorem slice_bound {m d P : ℕ} {H ε : ℝ} (x : ι → J ⊕ J → ℤ)
    {z : β → ℚ} (hz : Function.Injective z) (g : β → ι → α)
    (he : ∀ b i j, g b i = g b j → readLine (z b) (x i) = readLine (z b) (x j))
    (hm : Fintype.card ι ≤ m) (hx : ∀ i j, |(x i j : ℝ)| ≤ H)
    (hi : ∀ v : ι → ℚ, ∃ f, Low d f ∧ ∀ i, f (fun j => (x i j : ℚ)) = v i)
    (hb : AffineBudget m d P (Fintype.card β) H ε) :
    ∑ b, (loss univ (g b) : ℝ) ≤ Fintype.card β * (2 * ε * Fintype.card ι) := by
  obtain ⟨p,hp,hp',s,w,hw,hli,hv⟩ :=
    integral_rank_prime x hb.prime hm hb.height hx hi
  let _ : Fact p.Prime := ⟨hp'⟩
  obtain ⟨M,hn,hd,hs⟩ := minor p (fun i : ↥s => x i.val) w hw hli
  have hr : ((Fintype.card ι - s.card : ℕ) : ℝ) ≤ Fintype.card ι * ε := by
    refine le_of_mul_le_mul_right ?_ hb.weight
    rw [mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left hb.reduction (Nat.cast_nonneg _))
  let g' := fun b (i : ↥s) => g b i.val
  have hl := integer_specialization_losses M hn hz g' (by
    intro b i j hij
    apply hs
    intro k
    rw [rationalEval_line, rationalEval_line, he b i.val j.val hij])
  have hd' : (∑ b, (Fintype.card (↥s) - (univ.image (g' b)).card) : ℕ) ≤
      Fintype.card ι * (d * (P+1)) := by
    refine hl.trans (hd.trans ?_)
    rw [Fintype.card_coe]
    exact Nat.mul_le_mul (card_le_univ _) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hp))
  have hsum : ∑ b, loss univ (g b) ≤
      Fintype.card β * (Fintype.card ι - s.card) + Fintype.card ι * (d * (P+1)) := by
    refine (sum_le_sum (fun b (_ : b ∈ univ) => loss_restrict (g b) s)).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul]
    exact Nat.add_le_add_left hd' _
  rw [← Nat.cast_sum]
  refine (Nat.cast_le.mpr hsum).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hb.roots (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by ring)

end Affine
end ConnectedDS
