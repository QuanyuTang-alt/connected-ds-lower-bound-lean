module

public import ConnectedDS.SpectrumList
import Mathlib.Tactic.GCongr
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

variable {Ω : Type} [Fintype Ω] {p : Ω → Prop} {n k K b c C L : ℕ}

theorem rare_scale (h : prob p * rate k ^ b ≤ 3*C)
    (hc : C ≤ 2^c) (hb : 2+c+n ≤ (k+2)*b) : Rare p n := by
  have hc' : 3*(C:ℝ) ≤ 2^(2+c) := by
    rw [pow_add]
    apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
    exact_mod_cast hc
  unfold rate at h
  rw [← pow_mul] at h
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(2+c) by positivity)
  rw [one_mul,mul_assoc,← pow_add,add_comm n]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hb) (prob_nonneg _)).trans
    (h.trans hc')

theorem rare_layers {P : ℕ → Ω → Prop} (h : ∀ k < K, Rare (P k) (n+1+k)) :
    Rare (fun x => ∃ k < K, P k x) n := by
  induction K generalizing n P with
  | zero => exact Rare.false_of_exclusion (by simp)
  | succ K ih =>
    have h1 : Rare (P 0) (n+1) := h 0 (by omega)
    have h2 : Rare (fun x => ∃ k < K, P (k+1) x) (n+1) :=
      ih (P := fun k => P (k+1)) fun k hk =>
        (h (k+1) (by omega)).mono (fun _ => id) (by omega)
    apply (h1.or h2).mono _ le_rfl
    rintro x ⟨_|k,hk,hp⟩
    · exact .inl hp
    · exact .inr ⟨k,by omega,hp⟩

theorem cost_bound (L : ℕ) : cost (2^L)*2^L ≤ 2^(1+4*L) := by
  let m := 2^L
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by norm_num)
  have he : 2^(1+4*L) = 2*m^4 := by rw [pow_add,mul_comm 4 L,pow_mul,pow_one]
  rw [he]
  change ((m+m*m)*m)*m ≤ _
  have h : m+m*m ≤ 2*(m*m) := by nlinarith
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)).trans_eq (by ring)

omit [Fintype I] [DecidableEq I] in
theorem rich_submatrix (G : SimpleGraph I) (σ : Toss I r) (s : Set (Vertex I r)) :
    Adjacency ((X G σ).submatrix (Subtype.val : s → Vertex I r) Subtype.val) := by
  have ha := X_graph G σ
  exact ⟨fun i j => ha.bits i j,by rw [transpose_submatrix,ha.symm],fun i => ha.diag i⟩

omit [Fintype I] [DecidableEq I] in
theorem bound_one {A : Matrix I I ℤ} (h : Adjacency A) (i j : I) : |(A i j : ℝ)| ≤ 1 := by
  rcases h.bits i j with he|he <;> simp [he]

end Input
end ConnectedDS
