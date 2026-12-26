module

public import ConnectedDS.BorderDrop
public import ConnectedDS.CRT
public import ConnectedDS.Shortening
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℤ}

@[expose] def reduceM {I J : Type} (p : ℕ) (A : Matrix I J ℤ) :=
  A.map (Int.castRingHom (ZMod p))
@[expose] def reduceV (p : ℕ) (x : I → ℤ) := fun i => (x i : ZMod p)

theorem reduce_det (p : ℕ) (A : Matrix I I ℤ) :
    (reduceM p A).det = (A.det : ZMod p) :=
  ((Int.castRingHom (ZMod p)).map_det A).symm

omit [DecidableEq I] [Fintype I] in
theorem reduce_symm (p : ℕ) (hs : Aᵀ = A) : (reduceM p A)ᵀ = reduceM p A := by
  rw [reduceM,← Matrix.transpose_map,hs]

omit [DecidableEq I] [Fintype I] in
theorem reduce_one (p : ℕ) (A : Matrix I I ℤ) (x : I → ℤ) (a : ℤ) :
    reduceM p (oneMore A x a) = oneMore (reduceM p A) (reduceV p x) (a : ZMod p) := by
  rw [reduceM,oneMore,grow,fromBlocks_map]
  rfl

theorem reduce_singular (p : ℕ) : (reduceM p A).det = 0 ↔ p ∣ modulus A := by
  rw [reduce_det,ZMod.intCast_zmod_eq_zero_iff_dvd,modulus]
  exact Int.natCast_dvd

omit [DecidableEq I] in
theorem reduce_correction (p : ℕ) (v w : I → ℤ) :
    reduceV p (v + (2 : ℤ) • (A *ᵥ w)) =
      reduceV p v + (2 : ZMod p) • (reduceM p A *ᵥ reduceV p w) := by
  funext i
  simp [reduceV,reduceM,mulVec,dotProduct]

omit [DecidableEq I] in
theorem hit_short {p : ℕ} [Fact p.Prime] (hs : Aᵀ = A) {v : I → ℤ}
    (hh : Hits (reduceM p A) (reduceV p v)) (w : I → ℤ) :
    Hits (reduceM p A) (reduceV p (v + (2 : ℤ) • (A *ᵥ w))) := by
  obtain ⟨u,hu,hn⟩ := hh
  refine ⟨u,hu,?_⟩
  rw [reduce_correction,dotProduct_add,dotProduct_smul,dotProduct_mulVec,
    ← mulVec_transpose,reduce_symm p hs,hu,zero_dotProduct,smul_zero,add_zero]
  exact hn

@[expose] def MaxNull (A : Matrix I I ℤ) (a : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], nullity (reduceM p A) ≤ a

@[expose] def Good (A : Matrix I I ℤ) (v : I → ℤ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ∣ modulus A → Hits (reduceM p A) (reduceV p v)

theorem modulus_odd : Odd (modulus A) ↔ Odd A.det := by
  simp [modulus,Int.odd_iff,Nat.odd_iff]
  omega

end Border
end ConnectedDS
