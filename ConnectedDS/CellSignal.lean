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

@[expose] def sgn (b : Bool) (x : ℝ) : ℝ := if b then x else 1-x

@[expose] def chooseSide (i : Axis) (f : Fin B → ℝ) : Site B R → ℝ :=
  box (side i true) f + box (side i false) (fun j => 1-f j)

@[expose] def diffSide (i : Axis) (f : Fin B → ℝ) : Site B R → ℝ :=
  box (side i true) f - box (side i false) f

@[expose] def halfChoice (i : Axis) (f : Fin B → ℝ) (r : R) : Site B R → ℝ :=
  sheet r (fun j p => sgn (bit p i) (f j))

@[expose] def parity (x y : ℝ) := x + y - 2*(x*y)

theorem Binary.parity {x y : ℝ} (h : Binary x) (g : Binary y) : Binary (Cells.parity x y) := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> norm_num [Cells.parity,Binary]

theorem force_and {x y z : ℝ} (hx : Binary x) (hy : Binary y) (hz : Binary z)
    (h : Binary (x+y-2*z)) : z = x*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;>
    norm_num [Binary] at *

theorem Binary.sgn {x : ℝ} (h : Binary x) (b : Bool) : Binary (Cells.sgn b x) := by
  rcases h with rfl|rfl <;> cases b <;> simp [Cells.sgn,Binary]

theorem side_eq (f : Fin B → ℝ) (i : Axis) (j : Fin B) (t : Axis) (b : Bool) :
    chooseSide (R := R) i f (j,.inl (side t b)) = delta i t * sgn b (f j) := by
  cases b <;> simp [chooseSide,box,side,delta,sgn]

theorem diffSide_eq (f : Fin B → ℝ) (i : Axis) (j : Fin B) (t : Axis) (b : Bool) :
    diffSide (R := R) i f (j,.inl (side t b)) = delta i t * tone b * f j := by
  cases b <;> simp [diffSide,box,side,delta,tone]

theorem choose_binary {f : Fin B → ℝ} (hf : ∀ i, Binary (f i)) (i : Axis)
    (x : Site B R) : Binary (chooseSide i f x) := by
  rcases x with ⟨j,(z|⟨t,b⟩)|⟨s,p⟩⟩
  · simp [chooseSide,box,side,delta,Binary]
  · rw [side_eq];exact (delta_binary _ _).mul ((hf _).sgn _)
  · simp [chooseSide,box,Binary]

theorem halfChoice_binary {f : Fin B → ℝ} (hf : ∀ i, Binary (f i))
    (i : Axis) (r : R) (x : Site B R) : Binary (halfChoice i f r x) :=
  sheet_binary (fun j _ => (hf j).sgn _) _ _

theorem signal_decomp (f : Fin B → ℝ) (i : Axis) :
    chooseSide (R := R) i f = role (.inl (side i false)) + diffSide i f := by
  rw [role_box];funext x
  rcases x with ⟨j,z|⟨r,p⟩⟩ <;> simp [chooseSide,diffSide,box]; ring

theorem half_decomp (f : Fin B → ℝ) (i : Axis) (r : R) :
    halfChoice i f r = flat r (half i false) + slab r f (wave i) := by
  funext x
  rcases x with ⟨j,z|⟨s,p⟩⟩
  · simp [halfChoice,flat,slab,sheet]
  · simp only [halfChoice,flat,slab,sheet,Pi.add_apply,Pi.one_apply,one_mul,wave,half]
    cases bit p i <;> simp [sgn,tone,ind]; ring

@[expose] def diffLin (i : Axis) : (Fin B → ℝ) →ₗ[ℝ] Site B R → ℝ where
  toFun := diffSide i
  map_add' := by
    intros;funext x;rcases x with ⟨j,z|⟨s,p⟩⟩ <;> simp [diffSide,box]; ring
  map_smul' := by
    intros;funext x;rcases x with ⟨j,z|⟨s,p⟩⟩ <;> simp [diffSide,box]; ring

end Cells
end ConnectedDS
