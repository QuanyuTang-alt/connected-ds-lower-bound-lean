module

public import ConnectedDS.GraphPattern
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Finset Matrix Polynomial
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Patterns
variable {I : Type} [Fintype I] [DecidableEq I] {a j k L n : ℕ}

theorem loss_margin (hL : 10*(L+1) ≤ a) (hk : 4*k ≤ a^2) (hj : a < j) :
    k + L*(j+9) ≤ j.choose 2 := by
  have he : 2*j.choose 2 + j = j^2 := by
    rw [Nat.two_mul_choose_two, Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (by nlinarith)]
    ring
  have ha := Nat.mul_le_mul_left j (show 10*(L+1) ≤ j from by omega)
  have hb := Nat.mul_le_mul_left L (show 9 ≤ j from by omega)
  nlinarith

theorem amortize (hn : n+2 ≤ 2^L) (hL : 10*(L+1) ≤ a) (hk : 4*k ≤ a^2)
    (hj : a < j) : n^j * (n+2)^8 * (2^k*(n+1)) ≤ 2^j.choose 2 := by
  have h : n ≤ 2^L := by omega
  have h' : n+1 ≤ 2^L := by omega
  calc
    _ ≤ (2^L)^j * (2^L)^8 * (2^k*2^L) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      have := loss_margin hL hk hj
      gcongr; nlinarith

@[expose] def Uniform (G : SimpleGraph I) (a : ℕ) : Prop :=
  ∀ (F : Type) (_ : Field F) (φ : ℤ[X] →+* F),
    nullity ((charmatrix (G.adjMatrix ℤ)).map φ) ≤ a

/-- A single bound covers all characteristics and all eigenvalues. -/
theorem tail (hn : Fintype.card I + 2 ≤ 2^L) (hL : 10*(L+1) ≤ a) (hk : 4*k ≤ a^2) :
    (univ.filter (fun G : SimpleGraph I => ¬Uniform G a)).card * 2^k ≤
      2^((Fintype.card I).choose 2) := by
  let n := Fintype.card I
  let S := (range (n+1)).filter (a < ·)
  have h : (univ.filter (fun G : SimpleGraph I => ¬Uniform G a)) ⊆ S.biUnion (exceptional I) := by
    intro G hG
    have hg := (mem_filter.mp hG).2
    unfold Uniform at hg
    push Not at hg
    obtain ⟨F,hF,φ,hz⟩ := hg
    let _ := hF
    let M := (charmatrix (G.adjMatrix ℤ)).map φ
    exact mem_biUnion.mpr ⟨nullity M,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (null_le M)),hz⟩,mem_filter.mpr ⟨mem_univ _,F,hF,φ,rfl⟩⟩
  have h1 : S.card ≤ n+1 := (card_filter_le _ _).trans_eq (card_range _)
  apply (Nat.mul_le_mul_right _ (card_le_card h)).trans
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n+1 by omega)
  rw [Nat.mul_assoc, Nat.mul_comm (2^((Fintype.card I).choose 2)) (n+1)]
  apply le_trans _ (Nat.mul_le_mul_right _ h1)
  apply union_bound
  intro j hj
  obtain ⟨hr,hj⟩ := mem_filter.mp hj
  have h2 := amortize hn hL hk hj
  have h3 := card_exceptional (I := I) (j := j) (Nat.le_of_lt_succ (mem_range.mp hr))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^j.choose 2 by positivity)
  rw [Nat.mul_right_comm _ _ (2^j.choose 2)]
  apply (Nat.mul_le_mul_right _ h3).trans
  calc
    _ = 2^n.choose 2 * (n^j * (n+2)^8 * (2^k*(n+1))) := by unfold n; ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2

end Patterns
end ConnectedDS
