module

public import ConnectedDS.ProfileRank
public import ConnectedDS.Contact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

theorem overR_rat (p : ℤ[X]) :
    Polynomial.mapRingHom (Rat.castHom ℝ) (ratPoly p) = overR p := by
  change (p.map (Int.castRingHom ℚ)).map (Rat.castHom ℝ) = p.map (Int.castRingHom ℝ)
  rw [Polynomial.map_map]
  congr 1

theorem overR_coprime {p q : ℤ[X]} (h : IsCoprime (ratPoly p) (ratPoly q)) :
    IsCoprime (overR p) (overR q) := by
  rw [← overR_rat,← overR_rat q]
  exact h.map _

theorem coprime_ev {p q : ℤ[X]} {t : ℝ} (h : IsCoprime (ratPoly p) (ratPoly q))
    (hp : ev t p = 0) : ev t q ≠ 0 := by
  have hc : IsCoprime (ev t p) (ev t q) := (overR_coprime h).map (evalRingHom t)
  rw [hp,isCoprime_zero_left] at hc
  exact hc.ne_zero

open PathPoly

theorem path_nonvanishing {s : List ℤ} {t : ℝ} (hp : ev t (K s) = 0) :
    ev t U ≠ 0 ∧ ev t tau ≠ 0 ∧ ev t (K s.tail) ≠ 0 :=
  ⟨coprime_ev (K_U s) hp,coprime_ev (K_tau s) hp,coprime_ev (K_tail s) hp⟩

theorem overR_monic {p : ℤ[X]} (h : p.Monic) : (overR p).Monic :=
  h.map (Int.castRingHom ℝ)

theorem overR_degree (p : ℤ[X]) : (overR p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (Int.cast_injective (α := ℝ)) p

end ConnectedDS
