module

public import ConnectedDS.Chains
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace PathPoly
open Affine
variable {p : ℕ} [Fact p.Prime]

theorem T_at_one : T.eval 1 = 0 := by simp [T,tau]

theorem Y_at_one : Y.eval 1 = 1 := by norm_num [Y,U]

theorem K_at_one (s : List ℤ) : (K s).eval 1 = 1 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [recurrence, factor, eval_sub, eval_mul, eval_pow, T_at_one,
      Y_at_one, ih]
    ring

theorem red_one (f : ℤ[X]) : (red p f).eval 1 = ((f.eval 1 : ℤ) : ZMod p) := by
  simp [red]

theorem mod_T_ne (hp : 16 < p) : red p T ≠ 0 := by
  have hc : ((16 : ℤ) : ZMod p) ≠ 0 := by
    change ((16 : ℕ) : ℤ) |> (fun i => (i : ZMod p) ≠ 0)
    rw [Int.cast_natCast]
    intro he
    have ha := ZMod.val_natCast_of_lt hp
    rw [he,ZMod.val_zero] at ha
    omega
  rw [T,map_mul,map_pow,red_C]
  exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ (tau_monic.map _).ne_zero)

theorem three_ne (hp : 16 < p) : (3 : ZMod p) ≠ 0 := by
  intro he
  have ha := ZMod.val_natCast_of_lt (show 3 < p by omega)
  norm_num at ha
  rw [he, ZMod.val_zero] at ha
  omega

/-- Once two successive polynomials agree, cancel a single T and
evaluate at 1 to distinguish the leading symbol. -/
theorem decode_step {s t : List ℤ} {a b : ℤ} (hp : 16 < p)
    (h : red p (K (a::s)) = red p (K (b::t))) (hk : red p (K s) = red p (K t)) :
    (a : ZMod p) = (b : ZMod p) ∧ red p (path s).2 = red p (path t).2 := by
  have h3 := three_ne hp
  have ht := mod_T_ne hp
  rw [recurrence,recurrence] at h
  simp only [factor,map_sub,map_mul,map_pow,red_C,Int.cast_add,Int.cast_one,
    Int.cast_mul,Int.cast_ofNat,hk] at h
  have he : (C ((1 : ZMod p) + 3*b) - C (1 + (3 : ZMod p)*a)) * red p (K t) =
      C 9 * red p T * (red p (path s).2 - red p (path t).2) := by
    apply mul_left_cancel₀ ht
    linear_combination h
  have ha := congrArg (Polynomial.eval 1) he
  simp only [eval_mul,eval_sub,eval_C,red_one,K_at_one,T_at_one,Int.cast_one,
    Int.cast_zero,mul_zero,zero_mul,mul_one] at ha
  have hab : (a : ZMod p) = (b : ZMod p) := by
    apply mul_left_cancel₀ h3
    linear_combination -ha
  rw [hab,sub_self,zero_mul] at he
  have h9 : (9 : ZMod p) ≠ 0 := by
    rw [show (9 : ZMod p) = 3*3 by norm_num]
    exact mul_ne_zero h3 h3
  exact ⟨hab,sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left
    (mul_ne_zero (C_ne_zero.mpr h9) ht))⟩

theorem decode {s t : List ℤ} (hp : 16 < p) (hl : s.length = t.length)
    (h : red p (K s) = red p (K t)) (hk : red p (path s).2 = red p (path t).2) :
    s.map (Int.castRingHom (ZMod p)) = t.map (Int.castRingHom (ZMod p)) := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons a s ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      rw [path_tail,path_tail] at hk
      obtain ⟨ha,hb⟩ := decode_step hp h hk
      rw [List.map_cons,List.map_cons,ih (by simpa using hl) hk hb]
      exact congrArg (fun v => v :: _) ha

end PathPoly
end ConnectedDS
