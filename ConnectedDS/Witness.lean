module

public import ConnectedDS.Deletion
public import ConnectedDS.RowDivisibility
import Mathlib.Algebra.BigOperators.Pi

public section
open Matrix Module
noncomputable section
namespace ConnectedDS
variable {ι J R : Type} [CommRing R]

/-- An ordered word of coordinates is a monomial, with repetitions
permitted. This encoding works over every coefficient ring. -/
@[expose] def word (w : List J) (x : J → R) : R := (w.map x).prod

@[simp] theorem word_nil (x : J → R) : word [] x = 1 := rfl

@[simp] theorem word_cons (j : J) (w : List J) (x : J → R) :
    word (j :: w) x = x j * word w x := rfl

theorem map_word {S : Type} [CommRing S] (φ : R →+* S) (w : List J) (x : J → R) :
    φ (word w x) = word w (φ ∘ x) := by
  induction w with
  | nil => simp
  | cons j w ih => simp [ih]

variable [Fintype J]

/-- A linear relation valid on all monomial evaluations is valid on
all polynomial evaluations of the indicated degree. -/
theorem low_span {f : (J → ℚ) → ℚ} {d : ℕ} (hf : Low d f)
    (x : ι → J → ℚ) (l : Dual ℚ (ι → ℚ))
    (h : ∀ w : List J, w.length ≤ d → l (fun i => word w (x i)) = 0) :
    l (fun i => f (x i)) = 0 := by
  classical
  induction hf generalizing l with
  | const d c =>
    have he : (fun _ : ι => c) = c • (fun i => word [] (x i)) := by ext; simp
    rw [he, map_smul, h [] (Nat.zero_le d), smul_zero]
  | @add d f g _ _ ih jh =>
    change l ((fun i => f (x i)) + fun i => g (x i)) = 0
    rw [map_add, ih _ h, jh _ h, add_zero]
  | @linear_mul d g f _ ih =>
    let r : Dual ℚ (ι → ℚ) :=
      { toFun := fun u => l (fun i => g (x i) * u i)
        map_add' := by
          intro u v
          exact (congrArg l (show (fun i => g (x i) * (u+v) i) =
            (fun i => g (x i) * u i) + fun i => g (x i) * v i by ext; simp [mul_add])).trans
              (map_add l _ _)
        map_smul' := by
          intro a u
          exact (congrArg l (show (fun i => g (x i) * (a • u) i) =
            a • (fun i => g (x i) * u i) by ext; simp [mul_left_comm])).trans (map_smul l a _) }
    apply ih r
    intro w hw
    change l (fun i => g (x i) * word w (x i)) = 0
    have he : (fun i => g (x i) * word w (x i)) =
        ∑ j : J, g (Pi.single j 1) • (fun i => word (j :: w) (x i)) := by
      ext i
      rw [Finset.sum_apply]
      have hg : g (x i) = ∑ j : J, x i j * g (Pi.single j 1) := by
        conv_lhs => rw [pi_eq_sum_univ' (x i), map_sum]
        simp
      rw [hg, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply, smul_eq_mul, word_cons]
      ring
    rw [he, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, h _ (by simpa using hw), smul_zero]

variable [Fintype ι] [DecidableEq ι]

@[expose] def columnDet (M : Matrix ι ι ℚ) (j : ι) : Dual ℚ (ι → ℚ) where
  toFun v := (M.updateCol j v).det
  map_add' := det_updateCol_add M j
  map_smul' := det_updateCol_smul M j

/-- Replace columns successively by actual monomials. No coefficient
bound on the interpolation polynomials is needed. -/
theorem monomial_witness (x : ι → J → ℚ) {d : ℕ}
    (h : ∀ v : ι → ℚ, ∃ f, Low d f ∧ ∀ i, f (x i) = v i) :
    ∃ w : ι → List J, (∀ j, (w j).length ≤ d) ∧
      (Matrix.of fun i j => word (w j) (x i)).det ≠ 0 := by
  have aux : ∀ s : Finset ι, ∃ M : Matrix ι ι ℚ, M.det ≠ 0 ∧
      ∀ j ∈ s, ∃ w : List J, w.length ≤ d ∧ ∀ i, word w (x i) = M i j := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨M,hM,hs⟩ := ih
      obtain ⟨f,hf,he⟩ := h (fun i => M i j)
      have hn : ∃ w : List J, w.length ≤ d ∧ columnDet M j (fun i => word w (x i)) ≠ 0 := by
        by_contra! hz
        have h0 := low_span hf x (columnDet M j) hz
        change (M.updateCol j (fun i => f (x i))).det = 0 at h0
        simp only [he, updateCol_eq_self] at h0
        exact hM h0
      obtain ⟨w,hw,hne⟩ := hn
      refine ⟨M.updateCol j (fun i => word w (x i)), hne, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact ⟨w,hw, fun i => by rw [updateCol_self]⟩
      · obtain ⟨w',hw',h'⟩ := hs k hks
        exact ⟨w',hw', fun i => by rw [Matrix.updateCol_ne (show k ≠ j from by grind), h']⟩
  obtain ⟨M,hM,hs⟩ := aux Finset.univ
  choose w hw he using fun j => hs j (Finset.mem_univ _)
  refine ⟨w,hw,?_⟩
  rwa [show (Matrix.of fun i j => word (w j) (x i)) = M by ext i j; exact he j i]

theorem integral_witness (x : ι → J → ℤ) {d : ℕ}
    (h : ∀ v : ι → ℚ, ∃ f, Low d f ∧ ∀ i, f (fun j => (x i j : ℚ)) = v i) :
    ∃ w : ι → List J, (∀ j, (w j).length ≤ d) ∧
      (Matrix.of fun i j => word (w j) (x i)).det ≠ 0 := by
  obtain ⟨w,hw,hn⟩ := monomial_witness (fun i j => (x i j : ℚ)) h
  refine ⟨w,hw,fun hz => hn ?_⟩
  have he := congrArg (Int.castRingHom ℚ) hz
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_zero] at he
  refine Eq.trans (congrArg Matrix.det ?_) he
  ext i j
  rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, map_word]
  rfl

end ConnectedDS
