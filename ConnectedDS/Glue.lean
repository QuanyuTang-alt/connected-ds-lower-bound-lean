module

public import ConnectedDS.Sheet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Cells
variable {B d : ℕ} {R K L D X W : Type}

variable {I J : Type}

@[expose] def right (X : Type) : (I → ℝ) →ₗ[ℝ] (X ⊕ I) → ℝ where
  toFun := Sum.elim 0
  map_add' := by intros;funext x;cases x <;> simp
  map_smul' := by intros;funext x;cases x <;> simp

@[expose] def left (I : Type) : (X → ℝ) →ₗ[ℝ] (X ⊕ I) → ℝ where
  toFun f := Sum.elim f 0
  map_add' := by intros;funext x;cases x <;> simp
  map_smul' := by intros;funext x;cases x <;> simp

@[simp] theorem right_l (f : I → ℝ) (x : X) : right X f (.inl x) = 0 := rfl
@[simp] theorem right_r (f : I → ℝ) (x : I) : right X f (.inr x) = f x := rfl
@[simp] theorem left_l (f : X → ℝ) (x : X) : left I f (.inl x) = f x := rfl
@[simp] theorem left_r (f : X → ℝ) (x : I) : left I f (.inr x) = 0 := rfl

@[expose] def glue (P : Marked X K) (Q : Marked I K) (Z : J → Set I) :
    Marked (X ⊕ I) (K ⊕ J) where
  graph := P.attach Q
  sets := Sum.elim (fun k => Sum.inl '' P.sets k) (fun j => Sum.inr '' Z j)

variable (P : Marked X K) (Q : Marked I K) (Z : J → Set I)
theorem glue_col_l (k : K) :
    (glue P Q Z).cols.col (.inl k) = left I (P.cols.col k) := by
  funext v;cases v <;> rw [col_eq] <;> simp only [left_l,left_r,col_eq] <;> simp [glue]

theorem glue_col_r (j : J) : (glue P Q Z).cols.col (.inr j) =
    right X (fun v => ind (v ∈ Z j)) := by
  funext v;cases v <;> rw [col_eq] <;> simp [glue]

theorem glue_adj_l (x y : X) :
    (glue P Q Z).adj (.inl x) (.inl y) = P.adj x y := by rw [adj_eq,adj_eq]; rfl
theorem glue_adj_r (i j : I) :
    (glue P Q Z).adj (.inr i) (.inr j) = Q.adj i j := by rw [adj_eq,adj_eq];rfl
theorem glue_adj_lr (x : X) (j : I) : (glue P Q Z).adj (.inl x) (.inr j) =
    ind (∃ k, x ∈ P.sets k ∧ j ∈ Q.sets k) := by rw [adj_eq];rfl

variable [Fintype X] [Fintype I]
theorem right_sum (f : I → ℝ) : ∑ v, right X f v = ∑ i, f i := by simp [Fintype.sum_sum_type]

theorem glue_image (f : I → ℝ) :
    (glue P Q Z).adj *ᵥ right X f =
      left I (fun x => ∑ j, ind (∃ k, x ∈ P.sets k ∧ j ∈ Q.sets k) * f j)
      + right X (Q.adj *ᵥ f) := by
  funext v; cases v <;>
    simp only [mulVec,dotProduct,Fintype.sum_sum_type,right_l,right_r,mul_zero,
      sum_const_zero,glue_adj_r,glue_adj_lr,Pi.add_apply,left_l,left_r,add_zero,zero_add]

end Cells
end ConnectedDS
