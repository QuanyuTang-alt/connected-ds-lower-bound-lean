module

public import ConnectedDS.LowerPowers
public import ConnectedDS.CompactDet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix Finset
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Reader

namespace Arms

set_option linter.unusedSectionVars false

open Border

variable {V W U K : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype U] [DecidableEq U] [Fintype K] [DecidableEq K]

variable {L H : Type} [Fintype L] [DecidableEq L] [Fintype H] [DecidableEq H]
  {p : L × K → ℕ} {n τ d : ℝ} {P : Marked V K}

abbrev Layer (V K : Type) := V ⊕ Triple K
abbrev Nested (V K : Type) := Layer (Layer V K) K

@[expose] def rotate (V K : Type) : Nested V K ≃ Core V K :=
  let q : Triple K ≃ Triple K := (Equiv.sumAssoc K K K).trans (Equiv.sumComm K (K ⊕ K))
  let a := Equiv.sumCongr (Equiv.refl (Layer V K)) q
  let b := (Equiv.sumAssoc (Layer V K) (K ⊕ K) K).symm
  let c := Equiv.sumCongr (Equiv.sumAssoc V (Triple K) (K ⊕ K)) (Equiv.refl K)
  a.trans (b.trans c)

@[expose] def layer (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (D : Matrix K K ℤ) :=
  grow A (headCols Z) (path D)

@[expose] def next (V K : Type) [DecidableEq K] : Matrix (Layer V K) K ℤ :=
  fromRows 0 (fromRows 0 1)

theorem turn (A : Matrix V V ℤ) (Z : Matrix V K ℤ) :
    (core A Z).submatrix (rotate V K) (rotate V K) =
      layer (layer A Z 0) (next V K) (clique K) := by
  ext ((i|((i|i)|i))|((i|i)|i)) ((j|((j|j)|j))|((j|j)|j)) <;> try rfl
  · change (1 : Matrix K K ℤ) j i = (1 : Matrix K K ℤ) i j
    simp [Matrix.one_apply,eq_comm]
  · change (1 : Matrix K K ℤ) i j = (1 : Matrix K K ℤ) j i
    simp [Matrix.one_apply,eq_comm]

@[expose] def tweak (V : Type) (E : Matrix K K ℝ) : Matrix (Layer V K) (Layer V K) ℝ :=
  fromBlocks 0 0 0 (fromBlocks (fromBlocks E 0 0 0) 0 0 0)

theorem layer_form (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (D : Matrix K K ℤ)
    (E : Matrix K K ℝ) (t : ℝ) :
    t • (1 : Matrix (Layer V K) (Layer V K) ℝ) - realM (layer A Z D) - tweak V E =
    fromBlocks (t • (1 : Matrix V V ℝ) - realM A)
      (fromCols (fromCols (-(Z.map (Int.castRingHom ℝ))) 0) 0)
      (fromRows (fromRows (-(Z.map (Int.castRingHom ℝ))ᵀ) 0) 0)
      (pendant (t • (1 : Matrix K K ℝ) - realM D - E) (t • 1)) := by
  ext (i|((i|i)|i)) (j|((j|j)|j)) <;>
    simp [realM,layer,path,headCols,grow,tweak,pendant,Matrix.one_apply,eq_comm]

theorem det_layer (A : Matrix V V ℤ) (Z : Matrix V K ℤ) (D : Matrix K K ℤ)
    (E : Matrix K K ℝ) (t : ℝ) (ht : t*t = 1) :
    (t • (1 : Matrix (Layer V K) (Layer V K) ℝ) - realM (layer A Z D) - tweak V E).det =
    (t • (1 : Matrix V V ℝ) - realM A).det * (-t)^Fintype.card K := by
  rw [layer_form,det_two_levels _ _ _ _ t ht]

theorem tweak_zero : tweak V (0 : Matrix K K ℝ) = 0 := by
  ext (i|((i|i)|i)) (j|((j|j)|j)) <;> rfl

theorem horizontal_snd (W : Type) [Fintype W] [DecidableEq W] (p : L × K → ℕ) (c : ℝ) :
    Compact.horizontal (direct ((Sum.inr : K → W ⊕ K) ∘ Prod.snd)) p c =
      fromBlocks 0 0 0 (Compact.horizontal (direct Prod.snd) p c) := by
  have he : direct ((Sum.inr : K → W ⊕ K) ∘ Prod.snd) =
      fromRows (0 : Matrix W (L × K) ℝ) (direct Prod.snd) := by
    ext (i|i) j <;> simp [direct]
  rw [he]
  simp [Compact.horizontal,transpose_fromRows,fromRows_mul,mul_fromCols]
  ext (i|i) (j|j) <;> rfl

theorem moved_tweak (V : Type) (E : Matrix K K ℝ) :
    (fromBlocks (0 : Matrix (Wing V K) (Wing V K) ℝ) 0 0 E).submatrix
      (rotate V K) (rotate V K) = tweak (Layer V K) E := by
  ext ((i|((i|i)|i))|((i|i)|i)) ((j|((j|j)|j))|((j|j)|j)) <;> rfl

theorem real_turn (A : Matrix V V ℤ) (Z : Matrix V K ℤ) :
    (realM (core A Z)).submatrix (rotate V K) (rotate V K) =
      realM (layer (layer A Z 0) (next V K) (clique K)) := by
  rw [← turn]
  rfl

end Arms

end Reader
end ConnectedDS
