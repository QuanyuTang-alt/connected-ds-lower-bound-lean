module

public import ConnectedDS.Directions
public import ConnectedDS.Nodes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset Real
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

set_option linter.unusedSectionVars false

variable {V J I : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] [DecidableEq I]

variable {M : Matrix V V ℝ}

variable {U K L : Type} [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]
    [Fintype L] [DecidableEq L] {p : L × K → ℕ} {α : L × K → ℝ}
    {f f' : L × K → U} {v : K → U} {n P b D g W : ℝ} {o : L}

variable {T R ρ η τ κ d : ℝ}

open Polynomial
variable {A B : Probe U K n T} {i j : K} {m r : ℕ} {t : ℝ}

variable {u s ξ a : ℝ} {θ : K → Option K → K → ℝ}

@[expose] def gain (r u : ℝ) := 5*(r+1)*u * (51*2000^50 * (20*(r+1)))

structure Calibration (n T P g η κ d r u s ξ : ℝ) : Prop where
  fit : Fit P g η κ
  small : 16*d ≤ κ*P
  remote : 16*expense P n η d ≤ κ*P
  band : 0 ≤ T
  positive : 0 ≤ ξ
  tail : tolerance n T P 48 ≤ ξ
  absorb : 2*gain r u * κ ≤ 1
  exactness : P^10*(P*g)*(51*(3/s)^50*(2*gain r u*ξ)) < 1

structure Grid (p : L × K → ℕ) (α : L × K → ℝ) (P g κ u s : ℝ)
    (θ : K → Option K → K → ℝ) : Prop where
  dir : Directions θ u
  window : ∀ l, |P - α l| ≤ κ*P/4
  distinct : ∀ i, ∃ l l', α (l,i)+1 ≤ α (l',i)
  blocks : ∀ i b, b ≠ some i → ∃ row : Fin 51 → L,
    Nodes (fun k => P/α (row k,i)) s ∧
    (∀ l k, |P/α l - P/α (row k,i)| ≤ 2000*s) ∧
    ∀ k j, j ≠ i → |g * fieldAt p α (row k,i) j - θ i b j| ≤ κ

namespace Readout

variable (c : Readout A B p α P R g ρ η)
  (w : Grid p α P g κ u s θ)
  (e : Calibration n T P g η κ d (Fintype.card K) u s ξ)
  (h : Light A d)

include c w e h

theorem tuned_sample (l : L × K) :
    FitPort A P κ (α l) ∧ FitPort B P κ (α l) := by
  constructor
  · exact fit_port (c.samples.mid l) (fun i => le_trans
      (mul_le_mul_of_nonneg_left (h.degree i) (by norm_num)) e.small)
      e.fit.positive e.fit.small (w.window l)
  refine fit_port (c.samples.mid l) ?_ e.fit.positive e.fit.small (w.window l)
  intro i
  obtain ⟨l,l',hl⟩ := w.distinct i
  exact le_trans (mul_le_mul_of_nonneg_left (c.comp_degree h i hl) (by norm_num)) e.remote

theorem line_bound (ha : ∀ l, NormBound (A.value B P g 48 (P/α l)) a) (ha' : 0 ≤ a)
    (l : L × K) (i : K) (b : Option K) (hb : b ≠ some i) :
    |combine (A.value B P g 48 (P/α l)) i (multiplier A B i (θ i b))| ≤
      51*2000^50*(20*((Fintype.card K:ℝ)+1)*(κ*a+ξ)) := by
  obtain ⟨row,hr,hx,hθ⟩ := w.blocks i b hb
  rw [← Probe.eval_line]
  refine hr.value_bound (hx l) (A.degree_line ..) ?_
  intro k
  rw [Probe.eval_line]
  have hl := c.tuned_sample w e h (row k,i)
  exact compare_wave c e.fit (row k,i) _ (θ i b) (w.dir.short i b hb) (hθ k) hl.1 hl.2
    (A.residual_value B (c.samples.mid _) e.fit.gp e.band e.tail) (ha _) ha' e.positive

theorem improve (ha : ∀ l, NormBound (A.value B P g 48 (P/α l)) a) (ha' : 0 ≤ a)
    (l : L × K) :
    NormBound (A.value B P g 48 (P/α l)) (gain (Fintype.card K) u * (κ*a+ξ)) := by
  rw [gain, mul_assoc (5*_ * u),mul_assoc (51*2000^50)]
  have := e.fit.positive
  have := e.positive
  exact w.dir.bound h (by positivity) (c.line_bound w e h ha ha' l)

theorem eval_bound (l : L × K) :
    NormBound (A.value B P g 48 (P/α l)) (2*gain (Fintype.card K) u*ξ) := by
  let f := fun x : (L × K) × K × K =>
    |A.value B P g 48 (P/α x.1) x.2.1 x.2.2|
  obtain ⟨⟨l',i,j⟩,_,hh⟩ := exists_max_image univ f ⟨(l,l.2,l.2),mem_univ _⟩
  let a := f (l',i,j)
  have ha : ∀ l, NormBound (A.value B P g 48 (P/α l)) a :=
    fun l i j => hh (l,i,j) (mem_univ _)
  have ha' : 0 ≤ a := abs_nonneg _
  have hu : a ≤ gain (Fintype.card K) u * (κ*a+ξ) := c.improve w e h ha ha' l' i j
  intro r s
  exact le_trans (ha l r s) (by linarith [mul_le_mul_of_nonneg_right e.absorb ha'])

theorem equal_moments (i j : K) (k : ℕ) (hk : k ≤ 10) :
    A.moments k i j = B.moments k i j := by
  refine A.small_coeff B i j e.fit.scale e.fit.gap (m := 48) (by decide) ?_ k hk
  obtain ⟨row,hr,_,_⟩ := w.blocks i none (by simp)
  intro r _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (hr.coeff_bound (A.degree_test B P g 48 i j)
      (fun k => c.eval_bound w e h (row k,i) i j) r)
    (by have := e.fit.pp;have := e.fit.gp;positivity)) e.exactness

end Readout

end Reader
end ConnectedDS
