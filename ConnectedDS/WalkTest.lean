module

public import ConnectedDS.ShortWalk
public import Mathlib.Algebra.Field.ZMod
public import ConnectedDS.IntegralSpan
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Module Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Walks
variable {I K F : Type} [Fintype I] [Field F] {A : Matrix I I ℤ} {Y : K → I → ℤ}

@[expose] def Detects (F : Type) [Field F] (A : Matrix I I ℤ) (Y : K → I → ℤ) :=
  ∀ (t : F) (x : I → F), liftM F A *ᵥ x = t • x →
    (∀ k, liftV F (Y k) ⬝ᵥ x = 0) → x = 0

theorem Full.detects (h : Full F (short A Y)) (hs : Aᵀ = A) : Detects F A Y := by
  intro t x ht hx
  apply h
  rintro ⟨⟨n,hn⟩,k⟩
  change liftV F (walk A Y (n,k)) ⬝ᵥ x = 0
  clear hn
  induction n with
  | zero => simpa [walk] using hx k
  | succ n ih =>
    rw [walk_succ A Y (n,k),← dot_step hs,ht,dotProduct_smul,ih,smul_zero]

@[expose] def blind (F : Type) [Field F] (A : Matrix I I ℤ) (Y : K → I → ℤ) :
    Submodule F (I → F) where
  carrier := {x | ∀ j, liftV F (walk A Y j) ⬝ᵥ x = 0}
  zero_mem' := fun _ => dotProduct_zero _
  add_mem' := by intro x y hx hy j; rw [dotProduct_add,hx j,hy j,add_zero]
  smul_mem' := by intro c x hx j; rw [dotProduct_smul,hx j,smul_zero]

theorem Detects.full [IsAlgClosed F] (h : Detects F A Y) (hs : Aᵀ = A) :
    Full F (short A Y) := by
  intro x hx
  by_contra hn
  let B := blind F A Y
  let u : B := ⟨x,short_enough hx⟩
  have hu : u ≠ 0 := fun he => hn (congrArg Subtype.val he)
  let _ : Nontrivial B := ⟨u,0,hu⟩
  have hb : ∀ v ∈ B, (liftM F A).mulVecLin v ∈ B := by
    intro v hv j
    rw [mulVecLin_apply,dot_step hs,← walk_succ]
    exact hv _
  let L := (liftM F A).mulVecLin.restrict hb
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue L
  obtain ⟨v,hv⟩ := ht.exists_hasEigenvector
  apply hv.2
  apply Subtype.ext
  apply h t v.val (congrArg Subtype.val hv.apply_eq_smul)
  intro k
  simpa [walk] using v.property (0,k)

abbrev PrimeField (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

theorem walk_test [DecidableEq I] [Fintype K] (hs : Aᵀ = A)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime], Detects (PrimeField p) A Y) :
    Generates (walk A Y) := by
  apply generates_of_span (w := short A Y)
  · rintro _ ⟨⟨j,k⟩,rfl⟩
    exact ⟨(j,k),rfl⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hf⟩ := nonzero_square ((h p).full hs)
  exact ⟨f,fun hd => hf ((CharP.intCast_eq_zero_iff (PrimeField p) p _).mpr hd)⟩

end Walks
end ConnectedDS
