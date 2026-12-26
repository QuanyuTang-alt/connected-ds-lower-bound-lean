module

public import ConnectedDS.GraphUnits
public import ConnectedDS.WalkTest
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial Matrix Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Krylov
open Walks Patterns
variable {I F K : Type} [Fintype I] [DecidableEq I] [Field F] [Field K]
  {G : SimpleGraph I} {a : ℕ}

omit [DecidableEq I] in
theorem null_map (f : F →+* K) (M : Matrix I I F) :
    nullity M ≤ nullity (M.map f) := by
  obtain ⟨s,hs,C,hC⟩ := columns M
  have hr : (M.map f).rank ≤ M.rank := by
    conv_lhs => rw [← hC,Matrix.map_mul]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq
      ((Fintype.card_coe _).trans hs))
  have h1 := rank_null M
  have h2 := rank_null (M.map f)
  omega

omit [DecidableEq I] in
theorem null_mul (A B : Matrix I I F) :
    nullity (A*B) ≤ nullity A + nullity B := by
  have hh := rank_mul_ge A B
  have h1 := rank_null A
  have h2 := rank_null B
  have h3 := rank_null (A*B)
  omega

theorem uniform_linear (h : Uniform G a) (x : F) :
    nullity (aeval (Walks.liftM F (G.adjMatrix ℤ)) (X - C x)) ≤ a := by
  let φ := eval₂RingHom (Int.castRingHom F) x
  have he : aeval (Walks.liftM F (G.adjMatrix ℤ)) (X - C x) =
      -((charmatrix (G.adjMatrix ℤ)).map φ) := by
    rw [map_sub,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one]
    ext i j
    simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.map_apply,charmatrix_apply,Walks.liftM,
      map_sub,Matrix.smul_apply,Matrix.one_apply,diagonal_apply]
    by_cases he : i = j <;> simp [φ,he]
  rw [he,null_neg]
  exact h F inferInstance φ

theorem poly_closed [IsAlgClosed F] (h : Uniform G a) (p : F[X]) (hp : p ≠ 0) :
    nullity (aeval (Walks.liftM F (G.adjMatrix ℤ)) p) ≤ p.natDegree*a := by
  induction hd : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases hz : d = 0
    · have he := eq_C_of_natDegree_eq_zero (hd.trans hz)
      have hc : p.coeff 0 ≠ 0 := fun ht => hp (he.trans (by rw [ht,map_zero]))
      have hh : nullity (aeval (Walks.liftM F (G.adjMatrix ℤ)) p) = 0 := by
        rw [he,aeval_C,Algebra.algebraMap_eq_smul_one]
        apply null_ker.mpr
        intro x hx
        rw [smul_mulVec,one_mulVec] at hx
        exact (smul_eq_zero.mp hx).resolve_left hc
      rw [hh]
      exact Nat.zero_le _
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root p (by
      intro ht;exact hz (hd.symm.trans (natDegree_eq_of_degree_eq_some ht)))
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hx
    have hq' : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp)
    rw [hq,natDegree_mul (X_sub_C_ne_zero _) hq',natDegree_X_sub_C] at hd
    rw [hq,map_mul]
    apply (null_mul _ _).trans
    have hh := ih q.natDegree (by omega) q hq' rfl
    rw [← hd,add_mul,one_mul]
    exact Nat.add_le_add (uniform_linear h x) hh

theorem poly_bound (h : Uniform G a) (p : F[X]) (hp : p ≠ 0) :
    nullity (aeval (Walks.liftM F (G.adjMatrix ℤ)) p) ≤ p.natDegree*a := by
  let E := AlgebraicClosure F
  let f := algebraMap F E
  let g : Matrix I I F →+* Matrix I I E := f.mapMatrix
  have he : (algebraMap E (Matrix I I E)).comp f = g.comp (algebraMap F (Matrix I I F)) := by
    ext x i j
    by_cases hij : i = j <;> simp [g,algebraMap_matrix_apply,hij]
  have hh := null_map f (aeval (Walks.liftM F (G.adjMatrix ℤ)) p)
  have hg : g (Walks.liftM F (G.adjMatrix ℤ)) = Walks.liftM E (G.adjMatrix ℤ) := by
    ext i j
    simp [g,Walks.liftM]
  change _ ≤ nullity (g _) at hh
  rw [map_aeval_eq_aeval_map he,hg] at hh
  apply hh.trans
  simpa using poly_closed h (p.map f) (Polynomial.map_ne_zero hp)

end Krylov
end ConnectedDS
