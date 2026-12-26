module

public import ConnectedDS.ContactBound
public import ConnectedDS.WordSeparation
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Real Filter
open scoped Classical
noncomputable section
namespace ConnectedDS

open QuaternionWord PathPoly

/-- The free parameters of a list system. All block sizes are exact. -/
structure Scheme where
  j : ℕ
  B : ℕ

namespace Scheme
variable (S : Scheme) {N k : ℕ}

@[expose] def g := 2^S.j
@[expose] def d := S.g^7
@[expose] def L := 5^S.j
@[expose] def q := S.g*S.d
@[expose] def r := S.q*S.B
@[expose] def n := S.B * (S.d*S.g+1)

abbrev Lists := Word (2^S.j) S.d S.B
abbrev Values := Retained S.j S.d S.B

@[expose] def pole (u : S.Lists) := contact (Word.rows u) S.j S.r

theorem g_pos : 0 < S.g := by unfold g; positivity
theorem d_pos : 0 < S.d := pow_pos S.g_pos _
theorem q_pos : 0 < S.q := Nat.mul_pos S.g_pos S.d_pos

theorem r_eq : S.r = S.B*(S.d*2^S.j) := by unfold r q; rw [mul_comm _ S.B, mul_comm S.g]; rfl
theorem n_eq : S.n = S.r + S.B := by unfold n r q; ring
theorem n_le : S.n ≤ 2*S.r := by
  rw [S.n_eq]
  have h : S.B ≤ S.r := Nat.le_mul_of_pos_left _ S.q_pos
  omega

structure Adequate (N k : ℕ) : Prop where
  large : 256 ≤ N
  alphabet : 1024 ≤ S.g
  small : 2*S.g ≤ N
  weight : S.L ≤ N
  size : 200*(S.n + S.r + 1) ≤ N
  growth : 400 * scale N ≤ (S.r : ℝ) * log S.g
  log : 2 * (listFactor k : ℝ) ≤ √(Real.log N)
  window : 1 ≤ ConnectedDS.window N

theorem adequate_data (b : S.Adequate N k) (U : S.Values) :
    ∃ p, WordData S.pole (fun z : ↥U.values => z.val) N k p := by
  obtain ⟨p,hp,hg,hs⟩ := Nat.exists_prime_lt_and_le_two_mul S.g S.g_pos.ne'
  have hp' : Fact p.Prime := ⟨hp⟩
  have hα : window N^100 ≤ (Fintype.card S.Lists : ℝ) :=
    word_many (g := S.g) (by have := b.alphabet; omega) b.growth
  have ht : 16 < p := by have := b.alphabet; omega
  refine ⟨p,hp,hs.trans b.small,Subtype.val_injective,U.number b.window hα,
    contact_rare ht hg.le b.window b.log hα,?_⟩
  have hN := b.large
  have hsize := b.size
  obtain ⟨Z,hZ,hz⟩ := U.bit_height (by omega : 1 ≤ N) b.weight (by rw [← S.r_eq]; omega)
  have hi : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h1 : BitBound N 1 N := .of_le hi (by simp)
  have hh := h1.pow (show (N : ℝ) ≤ (N : ℝ)^1 by simp)
  refine ⟨N,_,Z,le_rfl,hh.mono hi (by decide),hZ,fun u => ?_,hz⟩
  apply contact_bound hN (hg.le.trans (hs.trans b.small)) b.weight
  erw [Word.length_rows (g := S.g) (d := S.d) (B := S.B) u]
  exact b.size

end Scheme
end ConnectedDS
