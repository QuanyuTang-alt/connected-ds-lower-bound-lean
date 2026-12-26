module

public import ConnectedDS.Compression

public section
open Matrix
noncomputable section
namespace ConnectedDS
variable {V K R S : Type} [CommRing R] [CommRing S]
  [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- Evaluate a multiaffine list, allowing a different denominator per
variable. The entire expression is multiplied by their product. -/
@[expose] def evaluateList (c : Finset K → R) (a b : K → R) : R :=
  ∑ I, c I * (∏ i ∈ I, b i) * ∏ i ∈ Iᶜ, a i

theorem map_evaluateList (f : R →+* S) (c : Finset K → R) (a b : K → R) :
    f (evaluateList c a b) = evaluateList (f ∘ c) (f ∘ a) (f ∘ b) := by
  simp [evaluateList, map_sum, map_prod]

theorem evaluateList_smul (c : Finset K → R) (a s : K → R) :
    evaluateList c a (fun i => a i * s i) = (∏ i, a i) * evaluateList c 1 s := by
  simp only [evaluateList, Pi.one_apply, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.prod_mul_prod_compl I a]
  ac_rfl

@[expose] def pickCols {ι : Type} (B C : Matrix ι K R) (I : Finset K) : Matrix ι K R :=
  of fun i j => if j ∈ I then C i j else B i j

@[expose] def pencil (A : Matrix (V ⊕ K) V R) (B C : Matrix (V ⊕ K) K R) (I : Finset K) :=
  (fromCols A (pickCols B C I)).det

omit [Fintype V] [DecidableEq V] in
theorem prod_pick {ι : Type} (B C : Matrix ι K R) (I : Finset K) (f : K → ι) :
    ∏ k, pickCols B C I (f k) k =
      (∏ k ∈ I, C (f k) k) * ∏ k ∈ Iᶜ, B (f k) k := by
  rw [← Finset.prod_mul_prod_compl I]
  congr 1
  · exact Finset.prod_congr rfl fun k hk => ite_eq_left hk
  · exact Finset.prod_congr rfl fun k hk => ite_eq_right (Finset.mem_compl.mp hk)

/-- Expand just the last k columns. Thus each variable appears at most
once, independently of the size of the graph. -/
theorem det_expand (A : Matrix (V ⊕ K) V R) (B C : Matrix (V ⊕ K) K R) (s : K → R) :
    (fromCols A (of fun i j => s j * C i j + B i j)).det =
      evaluateList (pencil A B C) 1 s := by
  simp only [det_apply', evaluateList, pencil, Fintype.prod_sum_type, fromCols_apply_inl,
    fromCols_apply_inr, of_apply, Pi.one_apply, Finset.prod_const_one, mul_one, Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset K)))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.prod_add, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  rw [prod_pick B C I (fun j => σ (Sum.inr j)), Finset.prod_mul_distrib]
  ac_rfl

theorem map_pencil (f : R →+* S)
    (A : Matrix (V ⊕ K) V R) (B C : Matrix (V ⊕ K) K R) (I : Finset K) :
    f (pencil A B C I) = pencil (A.map f) (B.map f) (C.map f) I := by
  rw [pencil, pencil, RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i (j | j) <;> simp [pickCols, apply_ite f]

/-- The bordered determinant uses k special columns. Their common
denominator has been cleared separately in each of those columns. -/
@[expose] def detList (A : Matrix V V R) (Y : Matrix V K R) (H : Matrix K K R) (d : R) :=
  pencil (fromRows A Yᵀ) (fromRows (Y * H) (d • 1)) (fromRows (d • Y) 0)

theorem map_detList (f : R →+* S)
    (A : Matrix V V R) (Y : Matrix V K R) (H : Matrix K K R) (d : R) :
    f ∘ detList A Y H d = detList (A.map f) (Y.map f) (H.map f) (f d) := by
  funext I
  rw [Function.comp_apply, detList, detList, map_pencil]
  congr 1
  · ext (i | i) j <;> simp
  · ext (i | i) j
    · simp [Matrix.mul_apply]
    · simp [Matrix.one_apply, apply_ite f]
  · ext (i | i) j <;> simp

theorem detList_formula (A : Matrix V V R) (Y : Matrix V K R) (H : Matrix K K R)
    (d : R) (s : K → R) :
    evaluateList (detList A Y (d • H) d) 1 s =
      d ^ Fintype.card K * (A - Y * (H + diagonal s) * Yᵀ).det := by
  rw [detList, ← det_expand, ← det_fromBlocks_one₂₂]
  let v : V ⊕ K → R := Sum.elim (fun _ => 1) (fun _ => d)
  have he : (∏ i, v i) = d ^ Fintype.card K := by simp [Fintype.prod_sum_type, v]
  rw [← he, ← det_mul_row]
  congr 1
  ext (i | i) (j | j)
  · simp [v]
  · simp [v, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_diagonal]
    ring
  · simp [v]
  · simp [v]

end ConnectedDS
