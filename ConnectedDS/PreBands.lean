module

public import ConnectedDS.FoundCliques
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

variable {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    {s : H → ℕ} {B : Matrix U U ℝ} {A : Matrix U H ℝ}

variable {P ρ n : ℝ} {o : I} {w : H → I} {p : H → ℕ} {D : Frame (plug s B A) I}

variable {t R T : ℝ} {f : H → U}

/-- Input needed before adding the complete subgraphs. -/
structure Base (B : Matrix U U ℝ) (n t : ℝ) : Prop where
  binary : Binary B
  size : (Fintype.card U:ℝ) ≤ n
  pos : 0 < n
  radius : 0 < t
  tiny : t ≤ n/10000
  density : n^2/2-n^2/10000 ≤ massOf B
  lower : ∀ x, -(t/2)*(x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)
  upper : ∀ x, x ⬝ᵥ (B *ᵥ x) ≤ (n/2+t/2)*(x ⬝ᵥ x)
  remainder : ∃ z, ∀ x, z ⬝ᵥ x = 0 → x ⬝ᵥ (B *ᵥ x) ≤ t/2*(x ⬝ᵥ x)

structure Layout (p : H → ℕ) (n P t R : ℝ) : Prop where
  pos : 0 < R
  gap : t + R < P
  small : 10000*P ≤ n
  cross : 4*(Fintype.card H:ℝ)*R ≤ t
  volume : 10000 * (Fintype.card H:ℝ) * (2*P+2*R) ≤ n
  low : ∀ i, P ≤ p i
  high : ∀ i, (p i:ℝ) + R ≤ 2*P
  narrow : ∀ i, (p i:ℝ) < R^2
  far : ∀ i j, i ≠ j → 2*R ≤ |(p i:ℝ) - p j|

theorem Base.residual (c : Base B n t) (h1 : t ≤ T) (h2 : T ≤ n/4) :
    Nonempty (Residual B n T) := by
  obtain ⟨z,hz⟩ := c.remainder
  refine residual_exists c.binary c.pos c.size h2 (by linarith [c.density,sq_nonneg n])
    z (fun x => le_trans ?_ (c.lower x)) (fun x hx => (hz x hx).trans ?_)
  · rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [c.radius]) (self_ge x)
  exact mul_le_mul_of_nonneg_right (by linarith [c.radius]) (self_ge x)

theorem exterior_bound (x : Space U p → ℝ) : exterior x ⬝ᵥ exterior x ≤ x ⬝ᵥ x := by
  rw [← sq_total x,Fintype.sum_sum_type,← sq_total]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))

theorem coord_le (x : V → ℝ) (i : V) : x i ^ 2 ≤ x ⬝ᵥ x := by
  rw [← sq_total];exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)

theorem cross_control (l : Layout p n P t R) (x : Space U p → ℝ) (f : H → U) (i : H) :
    -(2*R)*(x ⬝ᵥ x) ≤ piece x i ^2 + 2*piece x i*((direct f)ᵀ i ⬝ᵥ exterior x) ∧
    piece x i ^2 + 2*piece x i*((direct f)ᵀ i ⬝ᵥ exterior x) ≤ (2*P+2*R)*(x ⬝ᵥ x) := by
  have hp := schwarz x (tag U p i)
  rw [dot_tag,norm_tag] at hp
  have hv := coord_le x (.inl (f i))
  have hh := hp.trans (mul_le_mul_of_nonneg_left (l.narrow i).le (self_ge x))
  have hw := mul_le_mul_of_nonneg_left hv (sq_nonneg R)
  have ha : |piece x i * exterior x (f i)| ≤ R*(x ⬝ᵥ x) := by
    have hu : 0 < R := l.pos
    rw [show exterior x (f i) = x (.inl (f i)) from rfl]
    apply le_of_mul_le_mul_left _ hu
    rcases abs_choice (piece x i * x (.inl (f i))) with he|he <;>
      rw [he] <;> linarith [sq_nonneg (piece x i + R*x (.inl (f i))),
        sq_nonneg (piece x i - R*x (.inl (f i)))]
  rw [direct_dot]
  have he := mul_le_mul_of_nonneg_left (l.high i) (self_ge x)
  constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    sq_nonneg (piece x i),mul_nonneg l.pos.le (self_ge x)]

end Reader
end ConnectedDS
