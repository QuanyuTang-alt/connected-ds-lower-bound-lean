module

public import ConnectedDS.Resample
public import ConnectedDS.GridDual
public import ConnectedDS.FewPowers
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Chance
open Walks
variable {I J F : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field F]

@[expose] def digit (R : Type) [Zero R] [One R] (b : Bool) : R :=
  if b then 1 else 0

@[expose] def bits (R : Type) [Zero R] [One R] (x : I → Bool) := digit R ∘ x

theorem digit_inj (F : Type) [Field F] : Function.Injective (digit F) := by
  rintro (_|_) (_|_) <;> simp [digit]

omit [Fintype I] [DecidableEq I] in
theorem lift_bits (x : I → Bool) : liftV F (bits ℤ x) = bits F x := by
  funext i
  simp [bits,digit,liftV]

omit [DecidableEq I] in
theorem dot_bits (x : I → Bool) (v : I → F) : bits F x ⬝ᵥ v = partialSum v univ x := by
  apply sum_congr rfl
  intro i _
  simp [bits,digit]

omit [Fintype J] [DecidableEq J] in
theorem rare_affine {A : Matrix J I F} {P : (I → Bool) → Prop}
    (hp : ∀ x, P x → ∀ y, P y → A *ᵥ bits F x = A *ᵥ bits F y) : Rare P A.rank := by
  rw [rare_iff]
  have hh := Grid.affine A (digit_inj F) (univ.filter P)
    (fun x hx y hy => hp x (mem_filter.mp hx).2 y (mem_filter.mp hy).2)
  simpa [Fintype.card_fun] using hh

theorem rare_orthogonal (W : Submodule F (I → F)) :
    Rare (fun x : I → Bool => ∀ v ∈ W, v ⬝ᵥ bits F x = 0) (finrank F W) := by
  rw [rare_iff]
  have hh := Grid.annihilate W (digit_inj F)
    (univ.filter fun x : I → Bool => ∀ v ∈ W, v ⬝ᵥ bits F x = 0)
    (fun _ hx => (mem_filter.mp hx).2)
  simpa [Fintype.card_fun] using hh

theorem coin_dot {v : I → F} (hv : v ≠ 0) :
    prob (fun x : I → Bool => bits F x ⬝ᵥ v = 0) ≤ 1/2 := by
  suffices Rare (fun x : I → Bool => bits F x ⬝ᵥ v = 0) 1 by simpa using this.le
  rw [rare_iff]
  have hh := Grid.hyperplane (digit_inj F) hv (univ.filter fun x => bits F x ⬝ᵥ v = 0)
    (fun _ hx => by rw [dotProduct_comm];exact (mem_filter.mp hx).2)
  simpa [Fintype.card_fun] using hh

theorem independent_dots {v : I → F} (hv : v ≠ 0) (S : Finset J) :
    Rare (fun A : J → I → Bool => ∀ j ∈ S, bits F (A j) ⬝ᵥ v = 0) S.card := by
  rw [Rare,independent S (fun _ x => bits F x ⬝ᵥ v = 0),prod_const,← mul_pow]
  exact pow_le_one₀ (by exact mul_nonneg (prob_nonneg _) (by norm_num))
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp (coin_dot hv))

end Chance
end ConnectedDS
