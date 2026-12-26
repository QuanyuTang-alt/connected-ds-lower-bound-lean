module

public import ConnectedDS.DetHeight
public import Mathlib.Algebra.Field.ZMod

public section
open Matrix Real
noncomputable section
namespace ConnectedDS
variable {ι J : Type} [Fintype ι] [DecidableEq ι]

/-- Quantitative rank preservation, with a prime chosen for an entire
slice and a single evaluation determinant. -/
theorem rank_prime {m d P : ℕ} {H : ℝ} {A : Matrix ι ι ℤ}
    (hp : 2 ≤ P) (hm : Fintype.card ι ≤ m) (hh : 1 ≤ H)
    (hn : A.det ≠ 0) (ha : ∀ i j, |(A i j : ℝ)| ≤ H ^ d) :
    ∃ p ≤ P, p.Prime ∧ ∃ s : Finset ι,
      LinearIndependent (ZMod p) (fun i : ↥s => (A.map (Int.castRingHom (ZMod p))) i.val) ∧
      ((Fintype.card ι - s.card : ℕ) : ℝ) * primeWeight P ≤
        Fintype.card ι * (log ((m : ℝ) + 1) + d * log H) := by
  obtain ⟨p,hle,hp',hv⟩ := valuation_le hp hn
  let _ : Fact p.Prime := ⟨hp'⟩
  have hs : Function.Surjective (Int.castRingHom (ZMod p)) := by
    intro x
    exact ⟨(x.val : ℤ), by rw [Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  have hd : ∀ z : ℤ, Int.castRingHom (ZMod p) z = 0 → (p : ℤ) ∣ z :=
    fun z => (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp
  obtain ⟨s,hi,hf⟩ := det_dvd_independent _ hs hd A
  exact ⟨p,hle,hp',s,hi,(hv _ hf).trans (log_int_det_bound hm hh hn ha)⟩

omit [DecidableEq ι] in
theorem integral_rank_prime [Fintype J] {m d P : ℕ} {H : ℝ} (x : ι → J → ℤ)
    (hp : 2 ≤ P) (hm : Fintype.card ι ≤ m) (hh : 1 ≤ H)
    (hx : ∀ i j, |(x i j : ℝ)| ≤ H)
    (hi : ∀ v : ι → ℚ, ∃ f, Low d f ∧ ∀ i, f (fun j => (x i j : ℚ)) = v i) :
    ∃ p ≤ P, p.Prime ∧ ∃ s : Finset ι, ∃ w : ι → List J, (∀ j, (w j).length ≤ d) ∧
      LinearIndependent (ZMod p) (fun (i : ↥s) j => ((word (w j) (x i.val) : ℤ) : ZMod p)) ∧
      ((Fintype.card ι - s.card : ℕ) : ℝ) * primeWeight P ≤
        Fintype.card ι * (log ((m : ℝ) + 1) + d * log H) := by
  classical
  obtain ⟨w,hw,hn⟩ := integral_witness x hi
  obtain ⟨p,hle,hp',s,hs,hv⟩ := rank_prime hp hm hh hn
    (d := d) (fun i j => word_bound (x i) hh (hx i) (hw j))
  exact ⟨p,hle,hp',s,w,hw,hs,hv⟩

end ConnectedDS
