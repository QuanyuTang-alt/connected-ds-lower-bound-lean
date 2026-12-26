module

public import ConnectedDS.Expansion
public import ConnectedDS.Identification
public import Mathlib.Algebra.Polynomial.Roots

public section
open Filter Topology Matrix Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

/-- Evaluation of an integral polynomial on the real spectral axis. -/
@[expose] def ev (t : ℝ) : ℤ[X] →+* ℝ :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (Int.castRingHom ℝ))

@[simp] theorem ev_X (t : ℝ) : ev t X = t := by simp [ev]
@[simp] theorem ev_C (t : ℝ) (n : ℤ) : ev t (C n) = n := by simp [ev]

theorem eventually_ev_ne {p : ℤ[X]} (h : p ≠ 0) :
    ∀ᶠ t in atTop, ev t p ≠ 0 := by
  have hn : p.map (Int.castRingHom ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℝ))).mpr h
  exact (eventually_eval_ne_zero_cofinite hn).filter_mono atTop_le_cofinite

theorem poly_eq_of_eventually {p q : ℤ[X]} (he : ∀ᶠ t in atTop, ev t p = ev t q) :
    p = q := by
  by_contra h
  obtain ⟨t, ht, hn⟩ := (he.and (eventually_ev_ne (sub_ne_zero.mpr h))).exists
  exact hn (by rw [map_sub, ht, sub_self])

/-- A common denominator and the cleared common part. -/
structure KernelData (K : Type) where
  den : ℤ[X]
  num : Matrix K K ℤ[X]
  nz : den ≠ 0

/-- A substitution is represented with one denominator per mark. -/
structure Substitution (K : Type) where
  den : K → ℤ[X]
  num : K → ℤ[X]
  nz : ∀ k, den k ≠ 0

variable {V W K : Type}

@[expose] def KernelData.value (H : KernelData K) (t : ℝ) :=
  (ev t H.den)⁻¹ • H.num.map (ev t)

@[expose] def Substitution.value (z : Substitution K) (t : ℝ) (i : K) :=
  ev t (z.num i) / ev t (z.den i)

variable [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

@[expose] def Substitution.apply (z : Substitution K) (c : Finset K → ℤ[X]) :=
  evaluateList c z.den z.num

namespace Marked

/-- The actual coefficient list, multiplied by the k-th power of
the common denominator. No division occurs in the construction. -/
@[expose] def code (H : KernelData K) (P : Marked V K) : Finset K → ℤ[X] :=
  detList ((X : ℤ[X]) • (1 : Matrix V V ℤ[X]) - (P.graph.adjMatrix ℤ).map C)
    ((incidence P.sets).map C) H.num H.den

theorem eval_code (P : Marked V K) (H : KernelData K) {t : ℝ} (ht : ev t H.den ≠ 0)
    (s : K → ℝ) :
    evaluateList (ev t ∘ code H P) 1 s =
      ev t H.den ^ Fintype.card K * P.test H.value t s := by
  have ha : ((X : ℤ[X]) • (1 : Matrix V V ℤ[X]) - (P.graph.adjMatrix ℤ).map C).map (ev t) =
      shift P.adj t := by
    ext i j
    simp [shift, adj, Matrix.one_apply, apply_ite (ev t)]
  have hy : ((incidence P.sets).map C).map (ev t) = P.cols := by
    ext i j
    simp [cols]
  have hh : H.num.map (ev t) = ev t H.den • H.value t := by
    rw [KernelData.value, smul_smul, mul_inv_cancel₀ ht, one_smul]
  rw [code, map_detList, ha, hy, hh, detList_formula]
  rfl

/-- A generating input is identified by the integral list. -/
theorem identify_code {P Q : Marked V K} {H : KernelData K}
    (h : VanishingKernel H.value) (hp : P.Generating) (he : code H P = code H Q) :
    P.Same Q := by
  apply identify h hp
  filter_upwards [eventually_ev_ne H.nz] with t ht s
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card K) ht)
  rw [← P.eval_code H ht, ← Q.eval_code H ht, he]

theorem eval_substitution (P : Marked V K) (H : KernelData K) (z : Substitution K) :
    ∀ᶠ t in atTop, ev t (z.apply (code H P)) =
      (∏ i, ev t (z.den i)) * (ev t H.den ^ Fintype.card K * P.test H.value t (z.value t)) := by
  have hn : ∀ᶠ t in atTop, ∀ i, ev t (z.den i) ≠ 0 :=
    eventually_all.mpr fun i => eventually_ev_ne (z.nz i)
  filter_upwards [eventually_ev_ne H.nz, hn] with t ht hz
  have hz' : ev t ∘ z.num = fun i => (ev t ∘ z.den) i * z.value t i := by
    ext i
    exact (mul_div_cancel₀ _ (hz i)).symm
  rw [Substitution.apply, map_evaluateList, hz', evaluateList_smul, P.eval_code H ht]
  rfl

/-- Equality of spectra forces equality of the substituted integral
polynomials. It suffices to know the response identity at large t. -/
theorem cancel_code [Fintype W] [DecidableEq W]
    {P Q : Marked V K} {Z : Marked W K} {H : KernelData K} {z : Substitution K}
    (hd : Z.DisjointMarks)
    (hr : ∀ᶠ t in atTop, Z.response t = H.value t + diagonal (z.value t))
    (he : spectrum (P.attach Z) = spectrum (Q.attach Z)) :
    z.apply (code H P) = z.apply (code H Q) := by
  apply poly_eq_of_eventually
  filter_upwards [cancel hd hr he, P.eval_substitution H z, Q.eval_substitution H z]
    with t ht hp hq
  rw [hp, hq, ht]

end Marked
end ConnectedDS
