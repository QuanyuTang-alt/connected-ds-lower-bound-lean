module

public import ConnectedDS.LevelStep
public import ConnectedDS.BadPrimes
public import ConnectedDS.TrialTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Module
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Input
open Chance Walks Krylov
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] {r l : ℕ}
  {G : SimpleGraph I} {σ τ : Toss I r} {t : F} {x : Vertex I r → F}

abbrev Character := Option {p : ℕ // p.Prime}
@[expose] def Coef : Character → Type
  | none => ZeroField
  | some p => @PrimeField p.val ⟨p.2⟩
instance coefField : (d : Character) → Field (Coef d)
  | none => (inferInstance : Field ZeroField)
  | some p => by
    letI : Fact p.val.Prime := ⟨p.2⟩
    exact (inferInstance : Field (PrimeField p.val))
abbrev Mode := Σ d : Character, Coef d

@[expose] def freq (k : ℕ) := 2^(2*k+5)
@[expose] def rate (k : ℕ) := (2:ℝ)^(k+2)
theorem freq_pos (k : ℕ) : 0 < freq k := by unfold freq;positivity

theorem freq_mono : Monotone freq :=
  fun _ _ h => Nat.pow_le_pow_right (by norm_num) (by omega)

theorem rate_four (k : ℕ) : 4 ≤ rate k :=
  (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem rate_div (k : ℕ) : 2/(freq k:ℝ) = 1/(rate k)^2 := by
  unfold rate freq
  push_cast
  rw [← pow_mul,show 2*k+5 = (k+2)*2+1 by omega,pow_succ]
  field_simp

@[expose] def Slow (k : ℕ) : Mode → Prop
  | ⟨none,_⟩ => False
  | ⟨some p,t⟩ => p.val ≤ freq k ∧ t ∈ low (Coef (some p)) (freq k)

@[expose] def Quick (k : ℕ) (c : Mode) := k = 0 ∨ ¬ Slow k c

@[expose] def Rich (G : SimpleGraph I) (σ : Toss I r) (S : Finset (Fin r)) (K : ℕ) :=
  Wide σ S (sep (freq K)) ∧ Strong (G.adjMatrix ℤ) (cols ℤ (cables σ)) S (freq K)

variable {S : Finset (Fin r)} {k K : ℕ}

theorem Rich.spread (h : Rich G σ S K) (hu : Border.Units (G.adjMatrix ℤ))
    (hs : ∀ j ∈ S, j.val < l) (hx : x ∈ space G σ t l) (hn : x ≠ 0) :
    Spread (x ∘ Sum.inl) (sep (freq K)) := by
  have he := equations.mp hx
  exact h.1 F _ _ (fun h => hn (he.eq_zero h)) fun j hj hc => he.dot_zero hu (hs j hj) hc

theorem Rich.prime_atom {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (h : Rich G σ S K) (hu : Border.Units (G.adjMatrix ℤ))
    (hs : ∀ j ∈ S, j.val < l) (hk : k ≤ K) (ht : p ≤ freq k → t ∉ low F (freq k))
    (hx : x ∈ space G σ t l) (hn : x ≠ 0) :
    atom (x ∘ Sum.inl) univ 0 ≤ 1/(rate k)^2 := by
  rw [← rate_div]
  have he := equations.mp hx
  refine h.2.atom_prime (p := p) (freq_pos _) (freq_mono hk) ht he.base ?_
    (h.spread hu hs hx hn) _
  intro hz j hj
  have hz' (k : Fin r) : x (ctr k) = 0 := congrFun hz k
  exact (cable_dot hz' j).symm.trans (he.dot_zero hu (hs j hj) (hz' j))

theorem Rich.atom (h : Rich G σ S K) (hu : Border.Units (G.adjMatrix ℤ))
    (hs : ∀ j ∈ S, j.val < l) (hk : k ≤ K)
    (c : Mode) (ht : ¬ Slow k c) (x : Vertex I r → Coef c.1)
    (hx : x ∈ space G σ c.2 l) (hn : x ≠ 0) :
    Chance.atom (x ∘ Sum.inl) univ 0 ≤ 1/(rate k)^2 := by
  rcases c with ⟨_|p,t⟩
  · rw [← rate_div]
    let _ : CharZero (Coef none) := (inferInstance : CharZero ZeroField)
    apply zero_atom (freq_pos k)
    intro s hh
    apply h.spread hu hs hx hn
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (freq_mono hk) _))
  · let _ : Fact p.val.Prime := ⟨p.2⟩
    let _ : Algebra (ZMod p.val) (Coef (some p)) :=
      (inferInstance : Algebra (ZMod p.val) (PrimeField p.val))
    exact h.prime_atom (p := p.val) hu hs hk (fun hp he => ht ⟨hp,he⟩) hx hn

end Input
end ConnectedDS
