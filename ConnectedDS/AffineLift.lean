module

public import ConnectedDS.Witness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.Matrix.ToLin

public section
open Polynomial Matrix
noncomputable section
namespace ConnectedDS
variable {ι J E : Type}

theorem row_right_inverse {F : Type} [Field F] [Fintype ι] [DecidableEq ι]
    [Fintype J] (A : Matrix ι J F) (h : LinearIndependent F A.row) :
    ∃ B : Matrix J ι F, A * B = 1 := by
  classical
  have hinj : Function.Injective Aᵀ.mulVec := Matrix.mulVec_injective_iff.mpr (by simpa)
  obtain ⟨f,hf⟩ := Aᵀ.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  have he := congrArg LinearMap.toMatrix' hf
  rw [LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin, LinearMap.toMatrix'_id] at he
  exact ⟨f.toMatrix'ᵀ, by simpa using congrArg Matrix.transpose he⟩

namespace Affine
/-- The paired integral outputs of two jointly injective maps. -/
@[expose] def line (x : E ⊕ E → ℤ) (j : E) : ℤ[X] :=
  C (x (.inl j)) + X * C (x (.inr j))

@[expose] def liftCoord (p : ℕ) (x : E ⊕ E → ℤ) : E ⊕ E → ℤ[X] :=
  Sum.elim (fun j => X ^ p * line x j - X * (line x j) ^ p)
    (fun j => (line x j) ^ p - line x j)

@[expose] def red (p : ℕ) := Polynomial.mapRingHom (Int.castRingHom (ZMod p))

theorem line_degree (x : E ⊕ E → ℤ) (j : E) : (line x j).natDegree ≤ 1 := by
  apply natDegree_add_le_of_degree_le
  · simp
  · exact natDegree_mul_le.trans (by simp)

theorem liftCoord_degree (p : ℕ) (x : E ⊕ E → ℤ) (i : E ⊕ E) :
    (liftCoord p x i).natDegree ≤ p + 1 := by
  have hl (j : E) : ((line x j) ^ p).natDegree ≤ p := by
    simpa using natDegree_pow_le_of_le p (line_degree x j)
  cases i with
  | inl j =>
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (Nat.add_le_add (by simp) (line_degree x j))
    · rw [Nat.add_comm p 1]
      exact natDegree_mul_le.trans (Nat.add_le_add (by simp) (hl j))
  | inr j =>
    exact (natDegree_sub_le _ _).trans (max_le ((hl j).trans (by omega))
      ((line_degree x j).trans (by omega)))

variable (p : ℕ) [Fact p.Prime]

theorem frob_line (x : E ⊕ E → ℤ) (j : E) :
    (red p (line x j)) ^ p =
      C (x (.inl j) : ZMod p) + X ^ p * C (x (.inr j) : ZMod p) := by
  have hc (a : ℤ) : (C (a : ZMod p)) ^ p = C (a : ZMod p) := by
    rw [map_intCast]
    exact map_intCast (frobenius (ZMod p)[X] p) a
  have he : red p (line x j) =
      C (x (.inl j) : ZMod p) + X * C (x (.inr j) : ZMod p) := by simp [red, line]
  rw [he, add_pow_char, mul_pow, hc, hc]

/-- Frobenius recovers both original coordinates with the same
polynomial denominator X^p - X. -/
theorem red_liftCoord (x : E ⊕ E → ℤ) (i : E ⊕ E) :
    red p (liftCoord p x i) = (X ^ p - X) * C (x i : ZMod p) := by
  have he (j : E) : red p (line x j) =
      C (x (.inl j) : ZMod p) + X * C (x (.inr j) : ZMod p) := by simp [red, line]
  have hx : red p X = X := by simp [red]
  cases i <;> simp only [liftCoord, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, map_pow,
    frob_line, hx] <;> simp only [he] <;> ring

@[expose] def liftWord (p d : ℕ) (w : List (E ⊕ E)) (x : E ⊕ E → ℤ) : ℤ[X] :=
  (X ^ p - X) ^ (d - w.length) * word w (liftCoord p x)

omit [Fact p.Prime] in
theorem liftWord_degree {d : ℕ} {w : List (E ⊕ E)} (hw : w.length ≤ d) (x : E ⊕ E → ℤ) :
    (liftWord p d w x).natDegree ≤ d * (p + 1) := by
  have he : ((X ^ p - X : ℤ[X])).natDegree ≤ p + 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hm (v : List (E ⊕ E)) :
      (word v (liftCoord p x)).natDegree ≤ v.length * (p+1) := by
    induction v with
    | nil => simp
    | cons j t ih =>
      rw [word_cons, List.length_cons, Nat.succ_mul, add_comm]
      exact natDegree_mul_le.trans (Nat.add_le_add (liftCoord_degree _ _ _) ih)
  apply natDegree_mul_le.trans
  refine (Nat.add_le_add (natDegree_pow_le_of_le (d-w.length) he) (hm w)).trans ?_
  rw [← Nat.add_mul, Nat.sub_add_cancel hw]

theorem red_liftWord {d : ℕ} {w : List (E ⊕ E)} (hw : w.length ≤ d) (x : E ⊕ E → ℤ) :
    red p (liftWord p d w x) = (X ^ p - X) ^ d * C ((word w x : ℤ) : ZMod p) := by
  have hx : red p X = X := by simp [red]
  have he (v : List (E ⊕ E)) : red p (word v (liftCoord p x)) =
      (X ^ p - X) ^ v.length * C ((word v x : ℤ) : ZMod p) := by
    induction v with
    | nil => simp
    | cons j t ih =>
      rw [word_cons, map_mul, red_liftCoord, ih, word_cons, Int.cast_mul, map_mul, List.length_cons,
        pow_succ]
      ring
  rw [liftWord, map_mul, he, map_pow, map_sub, map_pow, hx, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hw]

omit [Fact p.Prime] in
theorem liftWord_eq {S : Type} [CommRing S] (φ : ℤ[X] →+* S) (d : ℕ)
    (w : List (E ⊕ E)) {x y : E ⊕ E → ℤ}
    (he : ∀ j, φ (line x j) = φ (line y j)) :
    φ (liftWord p d w x) = φ (liftWord p d w y) := by
  have hc : φ ∘ liftCoord p x = φ ∘ liftCoord p y := by
    funext i
    cases i <;> simp [liftCoord, he]
  rw [liftWord, liftWord, map_mul, map_mul, map_word, map_word, hc]

end Affine
end ConnectedDS
