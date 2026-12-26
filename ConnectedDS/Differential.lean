module

public import ConnectedDS.Low

public section
open Module Polynomial
noncomputable section
namespace ConnectedDS
variable {V : Type} [AddCommGroup V] [Module ℚ V]

/-- Polynomial difference quotients give both a linear functional at x
and polynomial functions of the second argument. -/
structure Differential (d : ℕ) (f : V → ℚ) (g : V → Dual ℚ V) : Prop where
  base : d = 0 → ∀ x, g x = 0
  low : ∀ v, Low (d - 1) (fun x => g x v)
  slope : ∀ x, ∃ B : V → Dual ℚ V, B x = g x ∧
    (∀ y, f y - f x = B y (y - x)) ∧ (∀ v, Low d (fun y => B y v))
  line : ∀ x v : V, ∃ p : ℚ[X], ∀ t : ℚ,
    f (x + t • v) = p.eval t ∧ g (x + t • v) v = p.derivative.eval t

namespace Differential
variable {d : ℕ} {f f' : V → ℚ} {g g' : V → Dual ℚ V}

theorem const (d : ℕ) (c : ℚ) :
    Differential d (fun _ : V => c) (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, fun _ => Low.const _ 0, ?_, ?_⟩
  · intro x
    exact ⟨fun _ => 0, rfl, fun _ => by simp, fun _ => Low.const _ 0⟩
  · exact fun _ _ => ⟨C c, fun _ => by simp⟩

theorem add (h : Differential d f g) (h' : Differential d f' g') :
    Differential d (fun x => f x + f' x) (fun x => g x + g' x) := by
  refine ⟨fun hd x => by simp [h.base hd, h'.base hd], fun v => (h.low v).add (h'.low v),
    ?_, ?_⟩
  · intro x
    obtain ⟨B, hb, he, hl⟩ := h.slope x
    obtain ⟨B', hb', he', hl'⟩ := h'.slope x
    refine ⟨fun y => B y + B' y, by simp only [hb, hb'], ?_, fun v => (hl v).add (hl' v)⟩
    intro y
    rw [LinearMap.add_apply, ← he, ← he']
    ring
  · intro x v
    obtain ⟨p, hp⟩ := h.line x v
    obtain ⟨q, hq⟩ := h'.line x v
    exact ⟨p + q, fun t => by simp [(hp t).1, (hq t).1, (hp t).2, (hq t).2]⟩

theorem linear_mul (l : Dual ℚ V) (hf : Low d f) (h : Differential d f g) :
    Differential (d+1) (fun x => l x * f x) (fun x => f x • l + l x • g x) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro v
    simp only [Nat.add_sub_cancel, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    apply (hf.mul_const (l v)).add
    by_cases hd : d = 0
    · simp only [h.base hd, LinearMap.zero_apply, mul_zero]
      exact Low.const _ _
    · exact ((h.low v).linear_mul l).mono (by omega)
  · intro x
    obtain ⟨B, hb, he, hl⟩ := h.slope x
    refine ⟨fun y => f y • l + l x • B y, by simp only [hb], ?_, ?_⟩
    · intro y
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ← he]
      rw [map_sub l]
      ring
    · intro v
      exact ((hf.mul_const (l v)).add ((hl v).const_mul (l x))).succ
  · intro x v
    obtain ⟨p, hp⟩ := h.line x v
    refine ⟨(C (l x) + X * C (l v)) * p, fun t => ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul,
      (hp t).1, (hp t).2, derivative_mul, derivative_C, derivative_X, eval_add, eval_mul,
      eval_C, eval_X, eval_zero, eval_one]
    exact ⟨trivial, by ring⟩

theorem constant_of_zero (h : Differential d f g) (hz : ∀ x v, g x v = 0) (x y : V) :
    f x = f y := by
  obtain ⟨p, hp⟩ := h.line x (y - x)
  have he : p.derivative = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    simp only [eval_zero, fun t => (hp t).2.symm, hz, Set.ofPred_true]
    exact Set.infinite_univ
  have h0 := (hp 0).1
  have h1 := (hp 1).1
  rw [eq_C_of_derivative_eq_zero he] at h0 h1
  simp only [zero_smul, one_smul, add_zero, add_sub_cancel, eval_C] at h0 h1
  exact h0.trans h1.symm

end Differential

theorem Low.differential {d : ℕ} {f : V → ℚ} (hf : Low d f) :
    ∃ g, Differential d f g := by
  induction hf with
  | const => exact ⟨_, Differential.const _ _⟩
  | add _ _ ih jh =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', hg'⟩ := jh
    exact ⟨_, hg.add hg'⟩
  | linear_mul l hf ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨_, hg.linear_mul l hf⟩

end ConnectedDS
