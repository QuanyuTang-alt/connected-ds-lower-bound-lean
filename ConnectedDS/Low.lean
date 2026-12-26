module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

public section
open Module
noncomputable section
namespace ConnectedDS
variable {V W ι : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- Coordinate-free polynomial functions with a bound on total degree.
The graded definition also permits a constant at any degree. -/
inductive Low : ℕ → (V → ℚ) → Prop where
  | const (d : ℕ) (c : ℚ) : Low d (fun _ => c)
  | add {d : ℕ} {f g : V → ℚ} (hf : Low d f) (hg : Low d g) :
      Low d (fun x => f x + g x)
  | linear_mul {d : ℕ} (l : Dual ℚ V) {f : V → ℚ} (hf : Low d f) :
      Low (d+1) (fun x => l x * f x)

namespace Low
variable {d e : ℕ} {f g : V → ℚ}

theorem succ (hf : Low d f) : Low (d+1) f := by
  induction hf with
  | const => exact const _ _
  | add _ _ ih jh => exact ih.add jh
  | linear_mul l _ ih => exact ih.linear_mul l

theorem mono (hf : Low d f) (h : d ≤ e) : Low e f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.succ

theorem linear (l : Dual ℚ V) : Low 1 (fun x => l x) := by
  simpa using linear_mul l (const 0 1)

theorem const_mul (c : ℚ) (hf : Low d f) : Low d (fun x => c * f x) := by
  induction hf with
  | const => exact const _ _
  | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
  | linear_mul l _ ih =>
    simp only [mul_left_comm c (l _)]
    exact ih.linear_mul l

theorem mul_const (hf : Low d f) (c : ℚ) : Low d (fun x => f x * c) := by
  simp only [mul_comm _ c]
  exact hf.const_mul c

theorem neg (hf : Low d f) : Low d (fun x => -f x) := by
  simpa using hf.const_mul (-1)

theorem sub (hf : Low d f) (hg : Low d g) : Low d (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Low d f) (hg : Low e g) : Low (d + e) (fun x => f x * g x) := by
  induction hf with
  | const _ c => exact (hg.const_mul c).mono (Nat.le_add_left _ _)
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | @linear_mul d l f _ ih =>
    rw [Nat.succ_add]
    simp only [mul_assoc]
    exact ih.linear_mul l

theorem pull (hf : Low d f) (L : W →ₗ[ℚ] V) : Low d (fun x => f (L x)) := by
  induction hf with
  | const => exact const _ _
  | add _ _ ih jh => exact ih.add jh
  | linear_mul l _ ih => exact ih.linear_mul (l.comp L)

theorem sum {s : Finset ι} {p : ι → V → ℚ} (h : ∀ i ∈ s, Low d (p i)) :
    Low d (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (V := V) d 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset ι} {p : ι → V → ℚ} (h : ∀ i ∈ s, Low d (p i)) :
    Low (s.card * d) (fun x => ∏ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (V := V) 0 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul,
      Nat.add_comm (s.card * d) d]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem det [Fintype ι] [DecidableEq ι] {A : V → Matrix ι ι ℚ}
    (h : ∀ i j, Low d (fun x => A x i j)) :
    Low (Fintype.card ι * d) (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  apply Low.sum
  intro σ _
  apply Low.const_mul
  rw [← Finset.card_univ]
  exact Low.prod (p := fun i x => A x (σ i) i) fun i _ => h _ _

theorem zero_degree (hf : Low 0 f) (x y : V) : f x = f y := by
  generalize he : 0 = d at hf
  induction hf with
  | const => rfl
  | add _ _ ih jh => exact congrArg₂ (· + ·) (ih he) (jh he)
  | linear_mul => omega

end Low
end ConnectedDS
