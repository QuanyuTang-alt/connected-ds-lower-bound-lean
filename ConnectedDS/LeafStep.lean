module

public import ConnectedDS.GraphSigns
public import ConnectedDS.GoodBorder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
open Matrix
open scoped Classical
noncomputable section
namespace ConnectedDS

namespace Border
variable {I : Type} [Fintype I] [DecidableEq I] {X : Matrix I I ℤ} {a l : ℕ}

omit [Fintype I] in
theorem signed_oneMore (X : Matrix I I ℤ) (x : I → ℤ) (s : ℤ) :
    signed s (oneMore X x 0) = oneMore (signed s X) (s • x) 1 := by
  ext (i|⟨⟩) (j|⟨⟩) <;> simp [signed,oneMore,grow,Matrix.one_apply]

theorem Limits.oneMore (h : Limits X a) (x : I → ℤ) : Limits (Border.oneMore X x 0) (a+1) := by
  intro s hs p hp
  rw [signed_oneMore,reduce_one]
  exact (null_up _ _ _).trans (Nat.add_le_add_right (h s hs p) _)

@[expose] def defect (X : Matrix I I ℤ) := nullity (reduceM 2 (signed 1 X))

theorem leaf_step (h : Adjacency X) (hl : defect X ≤ l+1) :
    ∃ x : I → ℤ, (∀ i, Bit (x i)) ∧ defect (oneMore X x 0) ≤ l := by
  by_cases hd : defect X = 0
  · refine ⟨0,fun _ => Or.inl rfl,?_⟩
    have ho := (odd_test (X := signed 1 X)).mpr hd
    have hg := grow_odd (x := 0) ho (fun _ => Even.zero)
    unfold defect
    rw [signed_oneMore,smul_zero]
    exact (odd_test.mp hg).le.trans (Nat.zero_le l)
  have hn : (reduceM 2 (signed 1 X)).det = 0 := by
    by_contra hh
    exact hd (null_det.mpr hh)
  obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hn
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
  let x : I → ℤ := Pi.single i 1
  have hh : Hits (reduceM 2 (signed 1 X)) (reduceV 2 x) := by
    have hx : reduceV 2 x = Pi.single i 1 := by ext j; simp [reduceV,x,Pi.single_apply]
    rw [hx]
    exact ⟨v,hv',by simpa⟩
  refine ⟨x,fun j => ?_,?_⟩
  · simp only [x,Pi.single_apply]
    split <;> simp [Bit]
  · rw [defect,signed_oneMore,one_smul,reduce_one]
    exact Nat.le_of_lt_succ ((hh.drop (reduce_symm 2 (sign_symm h 1)) _).trans_le hl)

theorem leaves_exist (h : Adjacency X) (hl : defect X ≤ l) (hm : Limits X a) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (Y : Matrix J J ℤ),
      Fintype.card J = Fintype.card I + l ∧ Adjacency Y ∧ Induces X Y ∧
        defect Y = 0 ∧ Limits Y (a+l) := by
  induction l generalizing I a with
  | zero => exact ⟨I,inferInstance,inferInstance,X,rfl,h,Induces.refl X,by omega,hm⟩
  | succ l ih =>
    obtain ⟨x,hx,hx'⟩ := leaf_step h hl
    have h' : Adjacency (oneMore X x 0) :=
      h.grow adjacency_zero (fun i j => hx i)
    obtain ⟨J,fj,dj,Y,hc,hy,he,hd,hn⟩ := ih h' hx' (hm.oneMore x)
    rw [Fintype.card_sum,Fintype.card_unit] at hc
    rw [show a+1+l = a+(l+1) by omega] at hn
    exact ⟨J,fj,dj,Y,by omega,hy,
      (induces_grow X (replicateCol Unit x) 0).trans he,hd,hn⟩

end Border
end ConnectedDS
