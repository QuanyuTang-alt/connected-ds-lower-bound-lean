module

public import ConnectedDS.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Filter Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

/-- Real coefficient specialization, with ev as its scalar evaluation. -/
@[expose] def overR : ℤ[X] →+* ℝ[X] := Polynomial.mapRingHom (Int.castRingHom ℝ)

theorem overR_injective : Function.Injective overR :=
  Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective

theorem eval_overR (p : ℤ[X]) (t : ℝ) : (overR p).eval t = ev t p := rfl

theorem real_poly_eq {p q : ℝ[X]} (he : ∀ᶠ t in atTop, p.eval t = q.eval t) : p = q := by
  by_contra h
  have hne := (eventually_eval_ne_zero_cofinite (sub_ne_zero.mpr h)).filter_mono
    (atTop_le_cofinite (α := ℝ))
  obtain ⟨t,ht,hn⟩ := (he.and hne).exists
  exact hn (by rw [eval_sub,ht,sub_self])

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {v : I → ℝ} {t : ℝ}

theorem char_eval (M : Matrix I I ℝ) (t : ℝ) :
    M.charpoly.eval t = (shift M t).det := by
  have he : Matrix.scalar I t = t • (1 : Matrix I I ℝ) := by
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [Matrix.eval_charpoly,he]
  rfl

theorem Profile.charpoly {p : ℤ[X]} {f : ℝ → ℝ} (h : Profile (shift A) v p f) :
    A.charpoly = overR p := by
  apply real_poly_eq
  filter_upwards [h] with t ht
  rw [char_eval,eval_overR,ht.1]

@[expose] def outer (v : I → ℝ) := replicateCol Unit v * replicateRow Unit v

theorem det_outer (h : IsUnit A.det) (v : I → ℝ) :
    (A + outer v).det = A.det * (1 + responseAt A v) := by
  rw [outer,det_add_replicateCol_mul_replicateRow h]
  congr 1
  rw [det_unique,
    Matrix.add_apply,Matrix.one_apply_eq]
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

theorem Profile.perturb {p d q : ℤ[X]} (hp : p ≠ 0)
    (h : Profile (shift A) v (p*d) (fun t => ev t q / ev t p)) :
    (A - outer v).charpoly = overR ((p+q)*d) := by
  apply real_poly_eq
  filter_upwards [h,eventually_ev_ne hp,
    (shift_asymptotics (tendsto_const_nhds (x := A))).1] with t ht hn hu
  rw [char_eval,show shift (A - outer v) t = shift A t + outer v by
    unfold shift; abel,det_outer hu,ht.1,ht.2,eval_overR,map_mul,map_mul,map_add]
  field_simp

end ConnectedDS
