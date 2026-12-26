module

public import ConnectedDS.SpectralRank
public import ConnectedDS.Nonvanishing
public import ConnectedDS.TwoPaths
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Polynomial Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

open PathPoly

/-- Precisely the spectral properties needed to separate repeated path factors. -/
structure SimpleFactor (p : ℝ[X]) : Prop where
  monic : p.Monic
  splits : p.Splits
  mult : ∀ t, p.rootMultiplicity t ≤ 1

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] [Fintype J] in
theorem signed_symm (A : Matrix I J ℝ) : (signedLevels A).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  unfold IsSymm signedLevels withPaths signedBlock
  simp [fromBlocks_transpose,transpose_fromRows,transpose_fromCols]

theorem Profile.simple {A : Matrix I I ℝ} {x : I → ℝ} {p q d : ℤ[X]}
    (hs : A.IsHermitian) (hm : p.Monic)
    (hp : Profile (shift A) x (p*d) (fun t => ev t q / ev t p))
    (hn : ∀ t, ev t p = 0 → ev t q ≠ 0 ∧ ev t d ≠ 0) :
    SimpleFactor (overR p) := by
  have hd : overR p ∣ A.charpoly := by rw [hp.charpoly,map_mul]; exact dvd_mul_right _ _
  have hne := A.charpoly_monic.ne_zero
  refine ⟨overR_monic hm,hs.splits_charpoly.of_dvd hne hd,fun t => ?_⟩
  by_cases ht : ev t p = 0
  · obtain ⟨hq,hd'⟩ := hn t ht
    refine (rootMultiplicity_le_rootMultiplicity_of_dvd hne hd t).trans (mult_one hs t x ?_)
    rw [hp.perturb hm.ne_zero,eval_overR,map_mul,map_add,ht,zero_add]
    exact mul_ne_zero hq hd'
  · rw [rootMultiplicity_eq_zero (show ¬ IsRoot (overR p) t from ht)]
    omega

theorem Realized.path_simple {A : Matrix I J ℝ} {x : I → ℝ} {s : List ℤ} {d : ℤ[X]}
    (h : Realized A x (K s * d) (fun t => ev t (K s.tail) / ev t (K s)))
    (hd : ∀ t, ev t U ≠ 0 → ev t d ≠ 0) : SimpleFactor (overR (K s)) := by
  apply Profile.simple (x := levelZero (Sum.elim x 0)) (q := U*tau*K s.tail) (d := d)
    (signed_symm A) (monic_K s)
  · unfold Realized at h
    filter_upwards [h] with t ht
    refine ⟨ht.1,?_⟩
    rw [ht.2,map_mul,map_mul,mul_div_assoc]
  · intro t ht
    obtain ⟨hu,ha,hk⟩ := path_nonvanishing ht
    rw [map_mul,map_mul]
    exact ⟨mul_ne_zero (mul_ne_zero hu ha) hk,hd t hu⟩

namespace Scheme
variable {S : Scheme}

theorem path_simple (h : 1024 ≤ S.g) (u : Word S.g S.d S.B) (cut : Bool) (hn : 2 ≤ S.n) :
    SimpleFactor (overR (pathFactor (Word.rows u) cut)) := by
  have hd (t : ℝ) (ht : ev t U ≠ 0) : ev t (pathPad S.n cut) ≠ 0 := by
    cases cut <;> simp [pathPad,Y,ht]
  have hh := pathProfile h u cut hn
  cases cut
  · exact Realized.path_simple (s := Word.rows u) hh hd
  · exact Realized.path_simple (s := (Word.rows u).tail) hh hd

end Scheme
end ConnectedDS
