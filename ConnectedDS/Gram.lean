module

public import ConnectedDS.Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
namespace ConnectedDS

variable {V W I K : Type} [Fintype V] [Fintype W]

/-- A finite integral combination of a possibly infinite family of columns. -/
@[expose] def mix (w : I → V → ℤ) (s : Finset I) (c : I → ℤ) : V → ℤ :=
  ∑ i ∈ s, c i • w i

/-- Every standard basis vector belongs to the integral span of the family. -/
@[expose] def Generates (w : I → V → ℤ) : Prop :=
  ∀ i : V, ∃ s : Finset I, ∃ c : I → ℤ, mix w s c = Pi.single i 1

theorem mix_pairing {u v : I → V → ℤ} {u' v' : I → W → ℤ}
    (h : ∀ i j, u i ⬝ᵥ v j = u' i ⬝ᵥ v' j)
    (s t : Finset I) (a b : I → ℤ) :
    mix u s a ⬝ᵥ mix v t b = mix u' s a ⬝ᵥ mix v' t b := by
  simp only [mix, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, h]

private theorem norm_zero {v : V → ℤ} : v ⬝ᵥ v = 0 ↔ v = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).trans <| by
    simp [funext_iff]

theorem transfer_zero {u : I → V → ℤ} {v : I → W → ℤ}
    (h : ∀ i j, u i ⬝ᵥ u j = v i ⬝ᵥ v j)
    (s : Finset I) (c : I → ℤ) :
    mix u s c = 0 ↔ mix v s c = 0 := by
  rw [← norm_zero, ← norm_zero (v := mix v s c), mix_pairing h]

theorem signed_unit {v : V → ℤ} (h : v ⬝ᵥ v = 1) :
    ∃ j : V, ∃ a : ℤ, |a| = 1 ∧ v = Pi.single j a := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! hz
    have h0 : v = 0 := funext hz
    simp [h0] at h
  have hle : v j * v j ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun k => v k * v k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hu : v j = 1 ∨ v j = -1 := by
    by_cases hp : 0 < v j
    · left
      have he : 1 ≤ v j := by omega
      nlinarith
    · right
      have he : v j ≤ -1 := by omega
      nlinarith
  have hs : v j * v j = 1 := by rcases hu with he | he <;> simp [he]
  refine ⟨j, v j, by rcases hu with he | he <;> simp [he], ?_⟩
  apply sub_eq_zero.mp
  rw [← norm_zero, sub_dotProduct, dotProduct_sub, dotProduct_sub, h]
  simp only [dotProduct_single, single_dotProduct, Pi.single_eq_same, hs]
  norm_num

/-- The walk column indexed by a length and a mark. -/
@[expose] noncomputable def walk (X : Matrix V V ℤ) (Y : K → V → ℤ) : ℕ × K → V → ℤ :=
  fun p => (X ^ p.1) *ᵥ Y p.2

/-- The (i,j) entry of the moment of order d. -/
@[expose] noncomputable def moment (X : Matrix V V ℤ) (Y : K → V → ℤ) (d : ℕ) (i j : K) : ℤ :=
  Y i ⬝ᵥ walk X Y (d,j)

theorem walk_succ (X : Matrix V V ℤ) (Y : K → V → ℤ) (p : ℕ × K) :
    walk X Y (p.1+1,p.2) = X *ᵥ walk X Y p := by
  simp only [walk, pow_succ', mulVec_mulVec]

theorem walk_pairing {X : Matrix V V ℤ} (hs : Xᵀ = X)
    (Y : K → V → ℤ) (p q : ℕ × K) :
    walk X Y p ⬝ᵥ walk X Y q = moment X Y (p.1+q.1) p.2 q.2 := by
  unfold moment walk
  simp only [pow_add, ← mulVec_mulVec, dotProduct_mulVec (Y p.2) (X ^ p.1),
    ← mulVec_transpose (X ^ p.1) (Y p.2), transpose_pow, hs]

/-- Equal moments through order two suffice to transfer identities between
the marks and their first images. -/
theorem transfer_first {X : Matrix V V ℤ} {Z : Matrix W W ℤ}
    {Y : K → V → ℤ} {T : K → W → ℤ} (hx : Xᵀ = X) (hz : Zᵀ = Z)
    (hm : ∀ d ≤ 2, ∀ i j, moment X Y d i j = moment Z T d i j)
    (s : Finset (Fin 2 × K)) (c : Fin 2 × K → ℤ) :
    mix (fun p : Fin 2 × K => walk X Y (p.1.val, p.2)) s c = 0 ↔
      mix (fun p : Fin 2 × K => walk Z T (p.1.val, p.2)) s c = 0 := by
  apply transfer_zero
  intro p q
  rw [walk_pairing hx, walk_pairing hz]
  exact hm _ (by dsimp; omega) _ _

private theorem mixed_action (X : Matrix V V ℤ) (w : I → V → ℤ)
    (s : Finset I) (a : I → ℤ) :
    X *ᵥ mix w s a = mix (fun i => X *ᵥ w i) s a := by
  simp only [mix, mulVec_sum, mulVec_smul]

private theorem entry_pair (X : Matrix V V ℤ) (i j : V) (a b : ℤ) :
    Pi.single i a ⬝ᵥ X *ᵥ Pi.single j b = a * (X i j * b) := by
  rw [single_dotProduct]
  exact congrArg (a * ·) (dotProduct_single (X i) b j)

/-- Equal moments determine a generating marked symmetric nonnegative
integer matrix, up to simultaneous permutation of its rows and columns. -/
theorem recover_marked {X Z : Matrix V V ℤ} {Y T : K → V → ℤ}
    (hx : Xᵀ = X) (hz : Zᵀ = Z)
    (nx : ∀ i j, 0 ≤ X i j) (nz : ∀ i j, 0 ≤ Z i j)
    (ny : ∀ k i, 0 ≤ Y k i) (nt : ∀ k i, 0 ≤ T k i)
    (gen : Generates (walk X Y))
    (hm : ∀ d i j, moment X Y d i j = moment Z T d i j) :
    ∃ e : V ≃ V, (∀ i j, X i j = Z (e i) (e j)) ∧ (∀ k i, Y k i = T k (e i)) := by
  have hg : ∀ p q, walk X Y p ⬝ᵥ walk X Y q = walk Z T p ⬝ᵥ walk Z T q := by
    intro p q
    rw [walk_pairing hx, walk_pairing hz, hm]
  have hg' : ∀ p q, walk X Y p ⬝ᵥ X *ᵥ walk X Y q =
      walk Z T p ⬝ᵥ Z *ᵥ walk Z T q := by
    intro p q
    rw [← walk_succ, ← walk_succ, hg]
  choose s c hs using gen
  let u := fun i => mix (walk Z T) (s i) (c i)
  have hu : ∀ i j, u i ⬝ᵥ u j = Pi.single i (1 : ℤ) ⬝ᵥ Pi.single j 1 := by
    intro i j
    dsimp only [u]
    rw [← mix_pairing hg, hs, hs]
  have units : ∀ i, ∃ j : V, ∃ a : ℤ, |a| = 1 ∧ u i = Pi.single j a := by
    intro i
    apply signed_unit
    rw [hu, single_dotProduct, Pi.single_eq_same, one_mul]
  choose f a ha hf using units
  have hinj : Function.Injective f := by
    intro i j h
    by_contra hne
    have h0 := hu i j
    rw [hf, hf, h, single_dotProduct, Pi.single_eq_same,
      single_dotProduct, Pi.single_eq_of_ne hne, mul_zero] at h0
    rcases mul_eq_zero.mp h0 with he | he
    · simpa [he] using ha i
    · simpa [he] using ha j
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), ?_, ?_⟩
  · intro i j
    have h := mix_pairing hg' (s i) (s j) (c i) (c j)
    rw [← mixed_action, ← mixed_action, hs, hs] at h
    change Pi.single i (1 : ℤ) ⬝ᵥ X *ᵥ Pi.single j 1 = u i ⬝ᵥ Z *ᵥ u j at h
    rw [hf, hf, entry_pair, entry_pair, one_mul, mul_one] at h
    have habs := congrArg (abs : ℤ → ℤ) h
    simp only [abs_mul, ha, abs_of_nonneg (nx i j), abs_of_nonneg (nz (f i) (f j)),
      one_mul, mul_one] at habs
    exact habs
  · intro k i
    have h : mix (walk X Y) (s i) (c i) ⬝ᵥ walk X Y (0,k) =
        u i ⬝ᵥ walk Z T (0,k) := by
      simp only [u, mix, sum_dotProduct, smul_dotProduct, hg]
    rw [hs, hf, single_dotProduct, single_dotProduct, one_mul] at h
    simp only [walk, pow_zero, one_mulVec] at h
    have habs := congrArg (abs : ℤ → ℤ) h
    simp only [abs_mul, ha, abs_of_nonneg (ny k i), abs_of_nonneg (nt k (f i)), one_mul] at habs
    exact habs

end ConnectedDS
