module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm

public section
open Polynomial Matrix
noncomputable section
namespace ConnectedDS
variable {ι : Type}

/-- The sum of the absolute coefficients. We use this bound also for
intermediate polynomials, so products do not incur a degree factor. -/
@[expose] def mass (p : ℤ[X]) : ℝ :=
  ∑ i ∈ p.support, |(p.coeff i : ℝ)|

theorem mass_nonneg (p : ℤ[X]) : 0 ≤ mass p := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeff_le_mass (p : ℤ[X]) (i : ℕ) : |(p.coeff i : ℝ)| ≤ mass p := by
  by_cases h : i ∈ p.support
  · exact Finset.single_le_sum (f := fun n => |(p.coeff n : ℝ)|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, Int.cast_zero, abs_zero]
    exact mass_nonneg p

theorem mass_eq_sum {p : ℤ[X]} {s : Finset ℕ} (h : p.support ⊆ s) :
    mass p = ∑ i ∈ s, |(p.coeff i : ℝ)| :=
  Finset.sum_subset h fun i _ hi => by simp [notMem_support_iff.mp hi]

@[simp] theorem mass_zero : mass 0 = 0 := by simp [mass]
@[simp] theorem mass_X : mass X = 1 := by simp [mass]
@[simp] theorem mass_neg (p : ℤ[X]) : mass (-p) = mass p := by simp [mass]

@[simp] theorem mass_monomial (n : ℕ) (a : ℤ) :
    mass (monomial n a) = |(a : ℝ)| := by
  rw [mass_eq_sum (support_monomial_subset n a)]
  simp

@[simp] theorem mass_C (a : ℤ) : mass (C a) = |(a : ℝ)| := mass_monomial 0 a

@[simp] theorem mass_one : mass 1 = 1 := by simpa using mass_C 1

theorem mass_add_le (p q : ℤ[X]) : mass (p + q) ≤ mass p + mass q := by
  rw [mass_eq_sum (support_add (p := p) (q := q)),
    mass_eq_sum (Finset.subset_union_left (s₁ := p.support) (s₂ := q.support)),
    mass_eq_sum (Finset.subset_union_right (s₁ := p.support) (s₂ := q.support)),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add, Int.cast_add]
  exact abs_add_le _ _

theorem mass_sum_le (s : Finset ι) (p : ι → ℤ[X]) :
    mass (∑ i ∈ s, p i) ≤ ∑ i ∈ s, mass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (mass_add_le _ _).trans (add_le_add le_rfl ih)

theorem mass_mul_le (p q : ℤ[X]) : mass (p * q) ≤ mass p * mass q := by
  have he : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      monomial (i + j) (p.coeff i * q.coeff j) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← Finset.sum_mul]
    exact (congrArg₂ (· * ·) (sum_monomial_eq p) (sum_monomial_eq q)).symm
  rw [he, mass, mass, mass, Finset.sum_mul]
  refine (mass_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (mass_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simp

theorem mass_prod_le (s : Finset ι) (p : ι → ℤ[X]) :
    mass (∏ i ∈ s, p i) ≤ ∏ i ∈ s, mass (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mass_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg _))

/-- Simultaneous degree and coefficient bounds. -/
structure Fits (p : ℤ[X]) (d : ℕ) (h : ℝ) : Prop where
  deg : p.natDegree ≤ d
  size : mass p ≤ h

namespace Fits
variable {p q : ℤ[X]} {d e : ℕ} {h k : ℝ}

theorem mono (hp : Fits p d h) (hd : d ≤ e) (hh : h ≤ k) : Fits p e k :=
  ⟨hp.deg.trans hd, hp.size.trans hh⟩

theorem nonneg (hp : Fits p d h) : 0 ≤ h := (mass_nonneg _).trans hp.size

theorem coeff (hp : Fits p d h) (i : ℕ) : |(p.coeff i : ℝ)| ≤ h :=
  (coeff_le_mass p i).trans hp.size

theorem zero (hk : 0 ≤ k) : Fits 0 d k := ⟨by simp, by simpa⟩

theorem neg (hp : Fits p d h) : Fits (-p) d h :=
  ⟨by simpa using hp.deg, by simpa using hp.size⟩

theorem add (hp : Fits p d h) (hq : Fits q d k) : Fits (p + q) d (h + k) :=
  ⟨natDegree_add_le_of_degree_le hp.deg hq.deg,
    (mass_add_le _ _).trans (add_le_add hp.size hq.size)⟩

theorem sub (hp : Fits p d h) (hq : Fits q d k) : Fits (p - q) d (h + k) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem mul (hp : Fits p d h) (hq : Fits q e k) : Fits (p * q) (d + e) (h * k) :=
  ⟨(natDegree_mul_le).trans (Nat.add_le_add hp.deg hq.deg),
    (mass_mul_le _ _).trans (mul_le_mul hp.size hq.size (mass_nonneg _) hp.nonneg)⟩

theorem sum {s : Finset ι} {p : ι → ℤ[X]} (hf : ∀ i ∈ s, Fits (p i) d h) :
    Fits (∑ i ∈ s, p i) d (s.card * h) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (hf i hi).deg), ?_⟩
  exact (mass_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi => (hf i hi).size)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]))

theorem prod {s : Finset ι} {p : ι → ℤ[X]} {D : ι → ℕ} {B : ι → ℝ}
    (hf : ∀ i ∈ s, Fits (p i) (D i) (B i)) :
    Fits (∏ i ∈ s, p i) (∑ i ∈ s, D i) (∏ i ∈ s, B i) := by
  exact ⟨(natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i hi => (hf i hi).deg),
    (mass_prod_le _ _).trans (Finset.prod_le_prod₀ (fun _ _ => mass_nonneg _)
      (fun i hi => (hf i hi).size))⟩

theorem unit_smul (hp : Fits p d h) (u : ℤˣ) : Fits (u • p) d h := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hp
  · simpa [Units.smul_def] using hp.neg

theorem det [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ[X]}
    {D : ι → ℕ} {B : ι → ℝ} (hf : ∀ i j, Fits (A i j) (D j) (B j)) :
    Fits A.det (∑ j, D j) ((Nat.factorial (Fintype.card ι) : ℝ) * ∏ j, B j) := by
  rw [Matrix.det_apply, ← Fintype.card_perm, ← Finset.card_univ]
  apply Fits.sum
  intro σ _
  exact (Fits.prod fun i _ => hf (σ i) i).unit_smul _

theorem pow (hp : Fits p d h) (n : ℕ) : Fits (p ^ n) (n * d) (h ^ n) := by
  simpa using (Fits.prod (p := fun _ : ℕ => p) (s := Finset.range n)
    (D := fun _ => d) (B := fun _ => h) (fun _ _ => hp))

end Fits
end ConnectedDS
