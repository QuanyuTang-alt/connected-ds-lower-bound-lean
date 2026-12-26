module

public import ConnectedDS.Weighing
public import ConnectedDS.SchemeSize
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Weighing

theorem binary (a n h : ℕ) (ha : 2*a ≤ n) (hh : h < 2^a) :
    Nonempty (Weighing (Fin (2^n)) h) := by
  induction a generalizing n h with
  | zero =>
    rw [pow_zero] at hh
    rw [show h = 0 by omega]
    exact ⟨zero _⟩
  | succ a ih =>
    rw [pow_succ] at hh
    obtain ⟨w⟩ := ih (n-2) (h/2) (by omega) (by omega)
    let L := Fin (2^(n-2))
    have hc : Fintype.card (Fin (2^n)) = Fintype.card ((L ⊕ L) ⊕ (L ⊕ L)) := by
      simp only [L,Fintype.card_sum,Fintype.card_fin]
      have ht : 2^n = 2^(n-2)*2*2 := by
        rw [← pow_succ,← pow_succ,show n-2+1+1 = n by omega]
      rw [ht]
      ring
    let e := Fintype.equivOfCardEq hc
    rcases (show h = 2*(h/2) ∨ h = 2*(h/2)+1 by omega) with he | he
    · exact he.symm ▸ (show Nonempty (Weighing (Fin (2^n)) (2*(h/2))) from
        ⟨w.double.pad.reindex e⟩)
    · exact he.symm ▸ (show Nonempty (Weighing (Fin (2^n)) (2*(h/2)+1)) from
        ⟨w.double.inc.reindex e⟩)

end Weighing

namespace Scheme
variable {S : Scheme}

theorem alphabet_exponent (h : 1024 ≤ S.g) : 10 ≤ S.j := by
  by_contra! hl
  have he : S.g < 2^10 := Nat.pow_lt_pow_right (by decide) hl
  omega

theorem weights_exist (h : 1024 ≤ S.g) (x : ℕ) (hx : x ≤ 13*S.L) :
    Nonempty (Weighing (Fin S.d) x) := by
  have hj := alphabet_exponent h
  have hd : S.d = 2^(S.j*7) := by rw [d,g,pow_mul]
  rw [hd]
  apply Weighing.binary (3*S.j+4) _ _ (by omega)
  have hg := S.L_le_cube
  rw [pow_add,pow_mul,show (2:ℕ)^4 = 16 by decide]
  have ht : 2^(3*S.j) = S.g^3 := by rw [g,Nat.mul_comm,pow_mul]
  have hp : 0 < S.g^3 := pow_pos S.g_pos _
  rw [← pow_mul,ht]
  omega

end Scheme
end ConnectedDS
