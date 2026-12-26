module

public import ConnectedDS.KeyFlags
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

variable {B d g : ℕ} {I R C K : Type}

@[expose] def Named (f : Letters I d g → ℝ) := ∃ q, ∀ l, flagFn q l = f l

theorem named_zero : Named (fun _ : Letters I d g => 0) :=
  ⟨.inl false,fun _ => by simp [flagFn]⟩
theorem named_one : Named (fun _ : Letters I d g => 1) :=
  ⟨.inl true,fun _ => by simp [flagFn]⟩
theorem named_delta {X : Type} (x y : X) : Named (fun _ : Letters I d g => delta x y) := by
  by_cases h : x = y
  · simp only [delta,h,ite_true];exact named_one
  · simp only [delta,h,ite_false];exact named_zero

structure Link (B : ℕ) (I : Type) (d g : ℕ) where
  mob : Bool
  fix : Fin B → Fin B → ℝ
  val : Letters I d g → ℝ
  fx : ∀ j k, SignValue (fix j k)
  va : ∀ l, SignValue (val l)
  step : EdgeStep fix
  rows : ∀ F : ℝ → ℝ, F 0 = 0 → UniformEnds (fun j => ∑ k, F (fix j k))
  cols : ∀ F : ℝ → ℝ, F 0 = 0 → UniformEnds (fun j => ∑ k, F (fix k j))
  signs : ∀ z : ℝ, z ≠ 0 → Named (fun l => ind (val l = z))

namespace Link

@[expose] def rev (x : Link B I d g) : Link B I d g where
  mob := x.mob
  fix j k := x.fix k j
  val := x.val
  fx j k := x.fx k j
  va := x.va
  step := by
    obtain ⟨a,b,h⟩ := x.step
    exact ⟨b,a,fun j k h' => (h k j h').symm⟩
  rows := x.cols
  cols := x.rows
  signs := x.signs

@[expose] def blank : Link B I d g where
  mob := false
  fix _ _ := 0
  val _ := 0
  fx _ _ := .zero
  va _ := .zero
  step := ⟨false,false,fun _ _ h => False.elim (h rfl)⟩
  rows _ _ _ _ _ := rfl
  cols _ _ _ _ _ := rfl
  signs z hz := by simp only [ind_false (Ne.symm hz)];exact named_zero

@[expose] def move (i : I) (k : Fin d) (v w : Fin g) (x : ℝ) (hx : SignValue x) :
    Link B I d g where
  mob := true
  fix _ _ := 0
  val l := if l i k v = w then x else 0
  fx _ _ := .zero
  va := by intro l;split;exact hx;exact .zero
  step := (blank (I := I) (d := d) (g := g)).step
  rows := (blank (I := I) (d := d) (g := g)).rows
  cols := (blank (I := I) (d := d) (g := g)).cols
  signs z hz := by
    by_cases he : x = z
    · refine ⟨.inr (i,k,v,w),fun l => ?_⟩
      by_cases h : l i k v = w <;> simp [h,flagFn,delta,he,Ne.symm hz]
    · have h0 : (fun l : Letters I d g => ind ((if l i k v = w then x else 0) = z)) = 0 := by
        funext l;by_cases h : l i k v = w <;> simp [he,h,Ne.symm hz]
      rw [h0];exact named_zero

@[expose] def atAddr (x : Link B I d g) (a : Fin B → Letters I d g) (j k : Fin B) :=
  if x.mob then delta j k * x.val (a j) else x.fix j k

@[expose] def mode (x : Link B I d g) (l : Letters I d g) (i : Axis) :=
  if x.mob then amplitude (x.val l) i else 0

theorem rev_at (x : Link B I d g) (a : Fin B → Letters I d g) (j k : Fin B) :
    x.rev.atAddr a j k = x.atAddr a k j := by
  by_cases h : j = k
  · subst j;rfl
  · simp [atAddr,rev,delta,h,Ne.symm h]

end Link

end Cells
end ConnectedDS
